/* 诶呀！大蟑螂 — 小工具离线包主逻辑（经典外置脚本，ES2017 / Chrome 61 基线） */
(function () {
  'use strict';

  var q = function (s) { return document.querySelector(s); };
  var start = q('#start'), hud = q('#hud'), pauseEl = q('#pause'), settingsEl = q('#settings'), resultEl = q('#result');
  var timeEl = q('#time'), scoreEl = q('#score'), hitsEl = q('#hits'), toast = q('#toast');
  var weapon = q('#weapon'), hitSlipper = q('#hitSlipper'), impact = q('#impact'), cursorBtn = q('#cursorBtn');
  var bootStatus = q('#bootStatus'), bootRetry = q('#bootRetry'), fallback = q('#fallback');
  var keyEls = Array.prototype.slice.call(document.querySelectorAll('.key'));
  var AudioCtor = window.AudioContext || window.webkitAudioContext;
  var THREE = window.THREE;

  var mode = 'normal', sound = true, sensitivity = 0.9, cameraHeight = 3.55;
  var paused = true, playing = false, interfaceMode = true;
  var remaining = 90, score = 0, hits = 0, swings = 0;
  var roaches = [], corpses = [], keys = {};
  var audioCtx = null, last = 0, spawnClock = 0, hintTimer = null;
  var yaw = 0, pitch = 0;
  var scene = null, camera = null, renderer = null, player = null, kitchen = null, lamp = null;
  var mats = null, raycaster = null, center = null;
  var booted = false, running = false, pageHidden = false, contextLost = false;
  var lowTier = false, degraded = false, monitorFrames = 0, monitorTime = 0;
  var DPR_CAP = 1.5;

  /* ---------- 启动与渲染档位 ---------- */
  function bufferScale() {
    var w = Math.max(1, innerWidth), h = Math.max(1, innerHeight);
    var budget = lowTier ? 1000000 : 2000000;
    return Math.max(.5, Math.min(window.devicePixelRatio || 1, DPR_CAP, Math.sqrt(budget / (w * h))));
  }
  function applyRendererSize() {
    if (!renderer || !camera) return;
    var w = innerWidth, h = innerHeight;
    renderer.setPixelRatio(bufferScale());
    renderer.setSize(w, h);
    camera.aspect = w / h;
    camera.updateProjectionMatrix();
  }
  function degrade() {
    if (degraded) return;
    degraded = true; lowTier = true;
    if (renderer.shadowMap) renderer.shadowMap.enabled = false;
    if (lamp) lamp.castShadow = false;
    applyRendererSize();
  }
  function monitor(dt) {
    if (degraded) return;
    monitorFrames++; monitorTime += dt;
    if (monitorTime >= 2) {
      if (monitorTime / monitorFrames > .045) degrade();
      monitorFrames = 0; monitorTime = 0;
    }
  }

  /* ---------- 几何合并：把同材质小物件合成单次 draw call ---------- */
  function optimizeGroup(group) {
    group.updateMatrixWorld(true);
    var buckets = {}, order = [], children = group.children.slice(), i, id, child, geo, g;
    for (i = 0; i < children.length; i++) {
      child = children[i];
      if (!child.isMesh) continue;
      id = child.material.uuid;
      if (!buckets[id]) { buckets[id] = { mat: child.material, geos: [] }; order.push(id); }
      geo = child.geometry;
      g = geo.index ? geo.toNonIndexed() : geo.clone();
      g.applyMatrix4(child.matrixWorld);
      buckets[id].geos.push(g);
      group.remove(child);
      geo.dispose();
    }
    for (var j = 0; j < order.length; j++) {
      var b = buckets[order[j]], total = 0, uvTotal = 0, k;
      for (k = 0; k < b.geos.length; k++) {
        total += b.geos[k].attributes.position.array.length;
        uvTotal += b.geos[k].attributes.position.count * 2;
      }
      var pos = new Float32Array(total), nor = new Float32Array(total), uv = new Float32Array(uvTotal);
      var po = 0, uo = 0, gg, a, n, u;
      for (k = 0; k < b.geos.length; k++) {
        gg = b.geos[k];
        a = gg.attributes.position.array; n = gg.attributes.normal ? gg.attributes.normal.array : null;
        u = gg.attributes.uv ? gg.attributes.uv.array : null;
        pos.set(a, po);
        if (n) nor.set(n, po);
        if (u) uv.set(u, uo);
        po += a.length; uo += gg.attributes.position.count * 2;
        gg.dispose();
      }
      var merged = new THREE.BufferGeometry();
      merged.setAttribute('position', new THREE.BufferAttribute(pos, 3));
      merged.setAttribute('normal', new THREE.BufferAttribute(nor, 3));
      merged.setAttribute('uv', new THREE.BufferAttribute(uv, 2));
      var mesh = new THREE.Mesh(merged, b.mat);
      mesh.castShadow = true; mesh.receiveShadow = true;
      group.add(mesh);
    }
  }

  /* ---------- 场景 ---------- */
  function makeCheckerTexture() {
    var c = document.createElement('canvas');
    c.width = 256; c.height = 256;
    var ctx = c.getContext('2d');
    if (!ctx) return null;
    for (var y = 0; y < 8; y++) for (var x = 0; x < 8; x++) {
      ctx.fillStyle = ((x + y) % 2 === 0) ? '#fffaf2' : '#9f829d';
      ctx.fillRect(x * 32, y * 32, 32, 32);
    }
    var t = new THREE.CanvasTexture(c);
    t.wrapS = THREE.RepeatWrapping; t.wrapT = THREE.RepeatWrapping;
    t.repeat.set(9, 8);
    return t;
  }
  function box(name, x, y, z, w, h, d, mat, rot) {
    var m = new THREE.Mesh(new THREE.BoxGeometry(w, h, d), mat);
    m.name = name; m.position.set(x, y, z); m.rotation.y = rot || 0;
    m.castShadow = true; m.receiveShadow = true; kitchen.add(m);
    return m;
  }
  function cyl(name, x, y, z, r, h, mat) {
    var m = new THREE.Mesh(new THREE.CylinderGeometry(r, r, h, 12), mat);
    m.name = name; m.position.set(x, y, z);
    m.castShadow = true; m.receiveShadow = true; kitchen.add(m);
    return m;
  }
  function buildKitchen() {
    var tex = makeCheckerTexture();
    var floorMat = tex
      ? new THREE.MeshStandardMaterial({ map: tex, roughness: .9 })
      : new THREE.MeshStandardMaterial({ color: '#e7d8e5', roughness: .9 });
    var floor = new THREE.Mesh(new THREE.PlaneGeometry(18, 16), floorMat);
    floor.name = 'floor'; floor.rotation.x = -Math.PI / 2; floor.position.y = .005;
    floor.receiveShadow = true; kitchen.add(floor);

    box('backWall', 0, 3.4, -8, 18, 7, .2, mats.wall);
    box('leftWall', -9, 3.4, 0, .2, 7, 16, mats.wall);
    box('rightWall', 9, 3.4, 0, .2, 7, 16, mats.wall);
    box('cabinetBase', 0, 2.15, -7.55, 17.3, 2.8, .8, mats.green);
    box('counter', 0, 3.63, -7.1, 17.6, .25, 1.25, mats.wood);
    box('upperCabinet', 3.1, 5.25, -7.65, 5.2, 2.1, .6, mats.green2);
    box('upperCabinet2', -2.2, 5.25, -7.65, 3.6, 2.1, .6, mats.green2);
    for (var i = 0; i < 8; i++) {
      var x = -7.4 + i * 2.1;
      box('cabinetDoor', x, 2.15, -7.1, 1.85, 2.35, .12, mats.green2);
      box('handle', x + .55, 2.2, -7.0, .06, .55, .06, mats.metal);
    }
    box('windowFrame', -5.2, 5.45, -7.76, 4.2, 3.1, .12, mats.metal);
    box('windowGlass', -5.2, 5.45, -7.84, 3.8, 2.7, .05, mats.glass);
    box('windowSky', -5.2, 6.25, -7.87, 3.7, 1.1, .02, new THREE.MeshStandardMaterial({ color: '#79cde4' }));
    box('windowView', -5.2, 4.65, -7.87, 3.7, 1.9, .02, new THREE.MeshStandardMaterial({ color: '#66c879' }));
    box('blind', -5.2, 7.12, -7.95, 4.3, .48, .18, new THREE.MeshStandardMaterial({ color: '#f1448e' }));
    box('sinkA', -4.35, 3.79, -7.12, 1.65, .12, .88, mats.metal);
    box('sinkB', -2.55, 3.79, -7.12, 1.65, .12, .88, mats.metal);
    cyl('faucet', -3.45, 4.28, -7.2, .08, .75, mats.metal).rotation.x = Math.PI / 2;
    box('dishRack', -6.95, 4.25, -7.08, 1.8, .9, .55, new THREE.MeshStandardMaterial({ color: '#318bc5' }));
    for (var p = 0; p < 5; p++) cyl('plate', -7.55 + p * .25, 4.72, -7.08, .2, .035, mats.metal);
    box('stove', .65, 3.78, -7.12, 2.55, .25, 1.05, mats.black);
    cyl('burner', .15, 3.96, -7.1, .34, .05, mats.metal);
    cyl('burner', 1.15, 3.96, -7.1, .34, .05, mats.metal);
    box('oven', .65, 1.65, -7.13, 2.3, 2.45, .62, mats.metal);
    box('ovenWindow', .65, 1.55, -6.78, 1.55, .8, .03, mats.black);
    for (var o = 0; o < 4; o++) box('ovenGrid', .15 + o * .34, 1.55, -6.74, .28, .07, .04, mats.metal);
    box('coffeeMaker', 3.25, 4.42, -7.05, .62, 1.25, .55, mats.pink);
    box('coffeeTop', 3.25, 5.08, -7.05, .72, .12, .65, mats.pink);
    box('kettle', 4.65, 4.2, -7.05, .95, .65, .75, mats.green2);
    box('utensilRail', -7.2, 6.05, -7.85, 3.7, .08, .08, mats.black);
    for (var u = 0; u < 4; u++) cyl('utensil', -8.3 + u * .8, 5.65, -7.84, .08, .72, mats.metal);
    box('island', 0, 1.7, 2.9, 4.2, 3.2, 1.4, mats.green);
    box('islandTop', 0, 3.42, 2.9, 4.5, .22, 1.7, mats.wood);
    cyl('bin', -6, 1.1, 2.8, .72, 2.1, mats.green);
    box('binLid', -6, 2.2, 2.8, 1.5, .12, 1.5, mats.black);
    box('table', 5.1, 2.2, -1.8, 3.2, .18, 1.7, mats.wood);
    var legs = [[3.8, -2.5], [6.4, -2.5], [3.8, -1.1], [6.4, -1.1]];
    for (var l = 0; l < legs.length; l++) cyl('leg', legs[l][0], 1.05, legs[l][1], .12, 2.2, mats.wood);
    optimizeGroup(kitchen);
  }

  /* ---------- 蟑螂 ---------- */
  function createRoach() {
    var g = new THREE.Group(); g.name = 'roach';
    var shell = new THREE.MeshStandardMaterial({ color: '#3a2118', roughness: .62, metalness: .08 });
    var shellLight = new THREE.MeshStandardMaterial({ color: '#6b3b25', roughness: .58 });
    var dark = new THREE.MeshStandardMaterial({ color: '#1b100d', roughness: .78 });
    var amber = new THREE.MeshStandardMaterial({ color: '#f0b23c', emissive: '#4b2600', emissiveIntensity: .35 });
    var stripeMat = new THREE.MeshStandardMaterial({ color: '#24130f', roughness: .72 });
    function part(geo, mat, pos, scale) {
      var m = new THREE.Mesh(geo, mat);
      m.position.set(pos[0], pos[1], pos[2]);
      if (scale) m.scale.set(scale[0], scale[1], scale[2]);
      m.castShadow = true; g.add(m); return m;
    }
    part(new THREE.SphereGeometry(.22, 16, 10), shell, [0, .1, .08], [1.25, .62, 1.45]);
    part(new THREE.SphereGeometry(.18, 16, 10), shellLight, [0, .13, .28], [1.2, .58, .95]);
    part(new THREE.SphereGeometry(.13, 14, 9), dark, [0, .13, -.23], [1.05, .7, .9]);
    part(new THREE.SphereGeometry(.08, 12, 8), amber, [-.065, .2, -.31], [.55, .55, .55]);
    part(new THREE.SphereGeometry(.08, 12, 8), amber, [.065, .2, -.31], [.55, .55, .55]);
    for (var i = 0; i < 3; i++) part(new THREE.BoxGeometry(.025, .012, .22), stripeMat, [0, .27, .02 + i * .16]);
    for (var side = -1; side <= 1; side += 2) for (var j = 0; j < 3; j++) {
      var z = -.18 + j * .2;
      var upper = part(new THREE.CylinderGeometry(.018, .028, .23, 8), shellLight, [side * .2, .02, z]);
      upper.rotation.z = side * (Math.PI / 2 - .42); upper.rotation.x = side * .12;
      var lower = part(new THREE.CylinderGeometry(.012, .02, .25, 8), dark, [side * .34, -.015, z + (j - 1) * .025]);
      lower.rotation.z = side * (Math.PI / 2 + .18); lower.rotation.x = -side * .18;
    }
    for (var s = -1; s <= 1; s += 2) {
      var a = part(new THREE.CylinderGeometry(.009, .014, .42, 8), shellLight, [s * .1, .22, -.42]);
      a.rotation.x = s * .3; a.rotation.z = s * .35;
      part(new THREE.SphereGeometry(.022, 8, 6), amber, [s * .17, .32, -.61]);
    }
    optimizeGroup(g);
    g.scale.set(1.08, 1.08, 1.08); g.position.y = .27;
    scene.add(g); return g;
  }
  function validPos() {
    for (var n = 0; n < 40; n++) {
      var onTable = Math.random() < .38;
      var x, z, y = .27, bounds = { minX: -7.5, maxX: 7.5, minZ: -6.5, maxZ: 6.5 };
      if (onTable) {
        if (Math.random() < .45) {
          x = THREE.MathUtils.randFloat(-1.45, 1.45); z = THREE.MathUtils.randFloat(2.35, 3.45); y = 3.7;
          bounds = { minX: -1.55, maxX: 1.55, minZ: 2.25, maxZ: 3.55 };
        } else {
          x = THREE.MathUtils.randFloat(3.85, 6.35); z = THREE.MathUtils.randFloat(-2.45, -1.15); y = 2.55;
          bounds = { minX: 3.7, maxX: 6.5, minZ: -2.6, maxZ: -1.0 };
        }
      } else {
        x = THREE.MathUtils.randFloat(-7.5, 7.5); z = THREE.MathUtils.randFloat(-6.5, 6.5);
      }
      if (Math.hypot(x - player.position.x, z - player.position.z) > 3.2 && !(x > -3.8 && x < .2 && z > 2 && z < 4.1)) {
        return { position: new THREE.Vector3(x, y, z), bounds: bounds, onTable: onTable };
      }
    }
    return { position: new THREE.Vector3(6, .27, 4), bounds: { minX: -7.5, maxX: 7.5, minZ: -6.5, maxZ: 6.5 }, onTable: false };
  }
  /* 每只蟑螂合并为 5 次 draw call；与厨房约 13 次合计受 100 / 50 预算约束 */
  function roachCap() { return lowTier ? (mode === 'hell' ? 7 : 6) : (mode === 'hell' ? 16 : 10); }
  function spawn() {
    var g = createRoach(), spot = validPos();
    g.position.copy(spot.position);
    var speed = mode === 'hell' ? THREE.MathUtils.randFloat(1.3, 2.2) : THREE.MathUtils.randFloat(.7, 1.25);
    var hp = mode === 'hell' ? 3 : 2;
    g.userData = {
      speed: speed, dir: Math.random() * Math.PI * 2, turn: THREE.MathUtils.randFloat(.5, 1.7),
      phase: Math.random() * 6, bounds: spot.bounds, onTable: spot.onTable, hp: hp, maxHp: hp, dead: false
    };
    roaches.push(g);
  }
  function clearRoaches() {
    for (var i = 0; i < roaches.length; i++) scene.remove(roaches[i]);
    for (var j = 0; j < corpses.length; j++) scene.remove(corpses[j]);
    roaches = []; corpses = [];
  }

  /* ---------- 音效、HUD、流程 ---------- */
  function beep(freq, dur) {
    if (!sound || !AudioCtor) return;
    try {
      if (!audioCtx) audioCtx = new AudioCtor();
      var o = audioCtx.createOscillator(), g = audioCtx.createGain();
      o.frequency.value = freq || 440; o.type = 'triangle';
      g.gain.setValueAtTime(.045, audioCtx.currentTime);
      g.gain.exponentialRampToValueAtTime(.001, audioCtx.currentTime + (dur || .07));
      o.connect(g); g.connect(audioCtx.destination);
      o.start(); o.stop(audioCtx.currentTime + (dur || .07));
    } catch (e) { /* 音效不可用时不影响游戏逻辑 */ }
  }
  function updateHud() {
    timeEl.textContent = Math.max(0, Math.ceil(remaining));
    scoreEl.textContent = score; hitsEl.textContent = hits;
  }
  function showHint() {
    clearTimeout(hintTimer);
    var h = q('#hint'); h.style.opacity = '1';
    hintTimer = setTimeout(function () { h.style.opacity = '.25'; }, 6500);
  }
  function setInterface(on) {
    interfaceMode = on;
    document.body.style.cursor = on ? 'default' : 'none';
    cursorBtn.textContent = on ? '🖱 进入视角' : '🖱 显示光标';
  }
  function startGame() {
    clearRoaches();
    remaining = 90; score = 0; hits = 0; swings = 0;
    paused = false; playing = true; spawnClock = 0;
    player.position.set(0, cameraHeight, 6.2);
    yaw = 0; pitch = 0; player.rotation.y = 0; camera.rotation.x = 0;
    start.classList.add('hidden'); resultEl.classList.add('hidden');
    pauseEl.classList.add('hidden'); settingsEl.classList.add('hidden');
    hud.classList.remove('hidden');
    setInterface(true);
    var count = lowTier ? (mode === 'hell' ? 6 : 5) : (mode === 'hell' ? 10 : 6);
    for (var i = 0; i < count; i++) spawn();
    updateHud(); beep(620, .12); showHint();
  }
  function openPause() {
    if (!playing) return;
    paused = true; pauseEl.classList.remove('hidden'); setInterface(true); beep(280, .08);
  }
  function closePause() {
    paused = false; pauseEl.classList.add('hidden'); setInterface(false); beep(520, .07);
  }
  function finish() {
    playing = false; paused = true; setInterface(true);
    q('#finalScore').textContent = score;
    q('#finalHits').textContent = hits;
    q('#accuracy').textContent = (swings ? Math.round(hits / swings * 100) : 0) + '%';
    resultEl.classList.remove('hidden');
    clearRoaches(); beep(760, .2);
  }
  function mainMenu() {
    playing = false; paused = true; clearRoaches();
    hud.classList.add('hidden'); pauseEl.classList.add('hidden');
    settingsEl.classList.add('hidden'); resultEl.classList.add('hidden');
    start.classList.remove('hidden'); setInterface(true);
  }

  /* ---------- 拍打与命中 ---------- */
  function hitTest() {
    raycaster.setFromCamera(center, camera);
    var found = raycaster.intersectObjects(roaches, true);
    if (!found.length) { beep(180, .06); return false; }
    var r = found[0].object;
    while (r.parent && !r.userData.speed) r = r.parent;
    if (!r.userData.speed) { beep(180, .06); return false; }
    var idx = roaches.indexOf(r);
    if (idx < 0) { beep(180, .06); return false; }
    var u = r.userData;
    var point = found[0].point.clone().project(camera);
    var hx = (point.x * .5 + .5) * innerWidth, hy = (-point.y * .5 + .5) * innerHeight;
    impact.style.left = hx + 'px'; impact.style.top = hy + 'px';
    hitSlipper.style.left = hx + 'px'; hitSlipper.style.top = hy + 'px';
    hitSlipper.classList.remove('show'); void hitSlipper.offsetWidth; hitSlipper.classList.add('show');
    weapon.classList.remove('hit'); void weapon.offsetWidth; weapon.classList.add('hit');
    impact.classList.remove('show'); void impact.offsetWidth; impact.classList.add('show');
    u.hp--;
    r.scale.multiplyScalar(.94);
    r.traverse(function (child) {
      if (child.material && child.material.emissive) {
        var m = child.material, old = m.emissive.clone(), oldI = m.emissiveIntensity;
        m.emissive.set('#ff6b3d'); m.emissiveIntensity = .65;
        setTimeout(function () { m.emissive.copy(old); m.emissiveIntensity = oldI; }, 120);
      }
    });
    if (u.hp <= 0) {
      roaches.splice(idx, 1); u.dead = true;
      r.rotation.x = Math.PI / 2; r.scale.set(1.35, .12, 1.35);
      r.position.y = (u.onTable ? (u.bounds.minZ > 0 ? 3.7 : 2.55) : .27) + .025;
      corpses.push(r);
      setTimeout(function () {
        var ci = corpses.indexOf(r);
        if (ci >= 0) { scene.remove(r); corpses.splice(ci, 1); }
      }, 3000);
      hits++; score += mode === 'hell' ? 150 : 100;
      toast.textContent = '啪！解决！尸体留下 3 秒 +' + (mode === 'hell' ? 150 : 100);
      spawn();
    } else {
      toast.textContent = '啪！还差 ' + u.hp + ' 下';
    }
    toast.classList.remove('show'); void toast.offsetWidth; toast.classList.add('show');
    setTimeout(function () { weapon.classList.remove('hit'); }, 130);
    beep(u.hp <= 0 ? 880 : 560, .09);
    return true;
  }
  function swing() {
    if (!playing || paused || interfaceMode) return;
    swings++;
    weapon.classList.remove('hit'); weapon.classList.remove('swing');
    void weapon.offsetWidth; weapon.classList.add('swing');
    hitTest();
  }
  function move(dt) {
    var v = new THREE.Vector3();
    if (keys.KeyW) v.z -= 1;
    if (keys.KeyS) v.z += 1;
    if (keys.KeyA) v.x -= 1;
    if (keys.KeyD) v.x += 1;
    for (var i = 0; i < keyEls.length; i++) {
      keyEls[i].classList.toggle('active', !!keys[keyEls[i].dataset.key]);
    }
    if (!v.length()) return;
    v.normalize();
    var speed = (keys.ShiftLeft || keys.ShiftRight ? 8.2 : 4.8) * dt;
    var sin = Math.sin(yaw), cos = Math.cos(yaw);
    var dx = v.x * cos + v.z * sin, dz = -v.x * sin + v.z * cos;
    player.position.x = THREE.MathUtils.clamp(player.position.x + dx * speed, -7.8, 7.8);
    player.position.z = THREE.MathUtils.clamp(player.position.z + dz * speed, -6.9, 6.8);
  }
  function updateRoaches(dt, now) {
    for (var i = 0; i < roaches.length; i++) {
      var r = roaches[i], u = r.userData;
      if (u.dead) continue;
      u.turn -= dt;
      if (u.turn <= 0) {
        u.turn = THREE.MathUtils.randFloat(.35, 1.5);
        u.dir += THREE.MathUtils.randFloat(-1.8, 1.8);
        if (mode === 'hell' && Math.random() < .35) {
          var toward = Math.atan2(player.position.x - r.position.x, player.position.z - r.position.z);
          u.dir = THREE.MathUtils.lerp(u.dir, toward, .7);
        }
      }
      var nx = r.position.x + Math.sin(u.dir) * u.speed * dt;
      var nz = r.position.z + Math.cos(u.dir) * u.speed * dt;
      if (nx < u.bounds.minX || nx > u.bounds.maxX || nz < u.bounds.minZ || nz > u.bounds.maxZ) {
        u.dir += Math.PI * .8;
      } else { r.position.x = nx; r.position.z = nz; }
      r.rotation.y = u.dir + Math.PI;
      r.position.y = (u.onTable ? (u.bounds.minZ > 0 ? 3.7 : 2.55) : .27) + Math.sin(now * .012 + u.phase) * .025;
    }
  }
  function loop(now) {
    if (!running || pageHidden || contextLost) return;
    requestAnimationFrame(loop);
    var dt = Math.min(.05, (now - last) / 1000); last = now;
    if (dt > 0) monitor(dt);
    if (playing && !paused) {
      remaining -= dt; move(dt); updateRoaches(dt, now); spawnClock += dt;
      var interval = mode === 'hell' ? 3.8 : 6.5;
      if (spawnClock > interval && roaches.length < roachCap()) { spawnClock = 0; spawn(); }
      if (remaining <= 0) finish();
      updateHud();
    }
    player.rotation.y = yaw; camera.rotation.x = pitch;
    renderer.render(scene, camera);
  }

  /* ---------- 事件绑定 ---------- */
  function on(sel, type, fn) { var el = q(sel); if (el) el.addEventListener(type, fn); }
  function bindEvents() {
    var modeBtns = document.querySelectorAll('.mode');
    for (var i = 0; i < modeBtns.length; i++) {
      modeBtns[i].addEventListener('click', function () {
        for (var k = 0; k < modeBtns.length; k++) modeBtns[k].classList.remove('active');
        this.classList.add('active'); mode = this.dataset.mode; beep(420, .05);
      });
    }
    on('#startBtn', 'click', function () { sound = q('#startSound').checked; startGame(); });
    on('#pauseBtn', 'click', openPause);
    on('#resumeBtn', 'click', closePause);
    on('#restartBtn', 'click', startGame);
    on('#menuBtn', 'click', mainMenu);
    on('#againBtn', 'click', startGame);
    on('#resultMenuBtn', 'click', mainMenu);
    on('#cursorBtn', 'click', function () { if (playing && !paused) setInterface(!interfaceMode); });
    on('#settingsBtn', 'click', function () {
      pauseEl.classList.add('hidden'); settingsEl.classList.remove('hidden'); setInterface(true);
    });
    on('#backGameBtn', 'click', function () {
      sound = q('#settingSound').checked; settingsEl.classList.add('hidden'); closePause();
    });
    on('#soundBtn', 'click', function () {
      sound = !sound;
      q('#settingSound').checked = sound; q('#startSound').checked = sound;
      q('#soundBtn').textContent = sound ? '🔊 音效' : '🔇 静音';
      beep(500, .05);
    });
    on('#settingSound', 'change', function (e) {
      sound = e.target.checked; q('#soundBtn').textContent = sound ? '🔊 音效' : '🔇 静音';
    });
    on('#sensitivity', 'input', function (e) {
      sensitivity = +e.target.value; q('#sensValue').textContent = sensitivity.toFixed(1);
    });
    on('#cameraHeight', 'input', function (e) {
      cameraHeight = +e.target.value; q('#heightValue').textContent = cameraHeight.toFixed(1);
      if (playing) player.position.y = cameraHeight;
    });

    renderer.domElement.addEventListener('click', function () {
      if (playing && !paused && interfaceMode) setInterface(false);
    });
    document.addEventListener('mousedown', function (e) {
      if (e.button === 0 && playing && !paused && !interfaceMode && e.target === renderer.domElement) swing();
    });
    document.addEventListener('mousemove', function (e) {
      if (playing && !paused && !interfaceMode) {
        yaw -= (e.movementX || 0) * .0035 * sensitivity;
        pitch -= (e.movementY || 0) * .0035 * sensitivity;
        pitch = THREE.MathUtils.clamp(pitch, -1.25, 1.25);
      }
    });
    document.addEventListener('keydown', function (e) {
      keys[e.code] = true;
      if (e.code === 'Escape' && playing) {
        if (paused) {
          if (!settingsEl.classList.contains('hidden') || !resultEl.classList.contains('hidden')) return;
          closePause();
        } else openPause();
      }
    });
    document.addEventListener('keyup', function (e) { keys[e.code] = false; });
    window.addEventListener('resize', applyRendererSize);
    document.addEventListener('visibilitychange', function () {
      pageHidden = document.hidden;
      if (pageHidden) { running = false; return; }
      if (contextLost) return;
      last = performance.now();
      if (!running) { running = true; requestAnimationFrame(loop); }
    });
    renderer.domElement.addEventListener('webglcontextlost', function (e) {
      e.preventDefault(); contextLost = true; running = false;
      playing = false; paused = true; fallback.classList.remove('hidden');
    });
    renderer.domElement.addEventListener('webglcontextrestored', function () {
      contextLost = false; fallback.classList.add('hidden');
      applyRendererSize(); last = performance.now();
      running = true; requestAnimationFrame(loop);
    });
    bindTouch();
  }
  function bindTouch() {
    var joystick = q('#joystick'), joystickKnob = q('#joystickKnob'),
      lookZone = q('#lookZone'), tapButton = q('#tapButton');
    var joyPointer = null, lookPointer = null, joyCenter = { x: 0, y: 0 }, lookLast = { x: 0, y: 0 };
    function joyUpdate(e) {
      var dx = e.clientX - joyCenter.x, dy = e.clientY - joyCenter.y;
      var dist = Math.min(50, Math.hypot(dx, dy)), a = Math.atan2(dy, dx);
      var x = Math.cos(a) * dist, y = Math.sin(a) * dist;
      joystickKnob.style.transform = 'translate(calc(-50% + ' + x + 'px),calc(-50% + ' + y + 'px))';
      keys.KeyA = x < -10; keys.KeyD = x > 10; keys.KeyW = y < -10; keys.KeyS = y > 10;
    }
    function joyEnd() {
      joyPointer = null; joystickKnob.style.transform = 'translate(-50%,-50%)';
      keys.KeyA = keys.KeyD = keys.KeyW = keys.KeyS = false;
    }
    joystick.addEventListener('pointerdown', function (e) {
      if (!playing || paused) return;
      joyPointer = e.pointerId;
      var r = joystick.getBoundingClientRect();
      joyCenter = { x: r.left + r.width / 2, y: r.top + r.height / 2 };
      if (joystick.setPointerCapture) joystick.setPointerCapture(e.pointerId);
      joyUpdate(e);
    });
    joystick.addEventListener('pointermove', function (e) { if (e.pointerId === joyPointer) joyUpdate(e); });
    joystick.addEventListener('pointerup', joyEnd);
    joystick.addEventListener('pointercancel', joyEnd);
    lookZone.addEventListener('pointerdown', function (e) {
      if (!playing || paused) return;
      lookPointer = e.pointerId; lookLast = { x: e.clientX, y: e.clientY };
      if (lookZone.setPointerCapture) lookZone.setPointerCapture(e.pointerId);
    });
    lookZone.addEventListener('pointermove', function (e) {
      if (e.pointerId !== lookPointer || !playing || paused) return;
      var dx = e.clientX - lookLast.x, dy = e.clientY - lookLast.y;
      lookLast = { x: e.clientX, y: e.clientY };
      yaw -= dx * .007 * sensitivity; pitch -= dy * .007 * sensitivity;
      pitch = THREE.MathUtils.clamp(pitch, -1.25, 1.25);
    });
    lookZone.addEventListener('pointerup', function () { lookPointer = null; });
    lookZone.addEventListener('pointercancel', function () { lookPointer = null; });
    tapButton.addEventListener('pointerdown', function (e) {
      e.preventDefault();
      if (playing && !paused) { if (interfaceMode) setInterface(false); swing(); }
    });
  }

  /* ---------- 初始化（可分阶段重试） ---------- */
  function boot() {
    if (booted) return;
    if (!THREE) throw new Error('图形库未加载');
    scene = new THREE.Scene();
    scene.background = new THREE.Color('#a7c7b3');
    scene.fog = new THREE.Fog('#a7c7b3', 12, 29);
    camera = new THREE.PerspectiveCamera(72, innerWidth / innerHeight, .05, 80);
    camera.rotation.order = 'YXZ';
    renderer = new THREE.WebGLRenderer({ antialias: false });
    renderer.shadowMap.enabled = true;
    renderer.shadowMap.type = THREE.PCFSoftShadowMap;
    document.body.insertBefore(renderer.domElement, document.body.firstChild);
    var hemi = new THREE.HemisphereLight('#fff4cf', '#294239', 2.3); scene.add(hemi);
    lamp = new THREE.PointLight('#ffe4a7', 4, 18, 2);
    lamp.position.set(0, 4.6, -1); lamp.castShadow = true;
    lamp.shadow.mapSize.set(512, 512); scene.add(lamp);
    scene.add(new THREE.AmbientLight('#b7e0c5', .5));
    player = new THREE.Object3D(); player.position.set(0, cameraHeight, 6.2);
    scene.add(player); player.add(camera);
    mats = {
      wall: new THREE.MeshStandardMaterial({ color: '#fff9f3', roughness: 1 }),
      green: new THREE.MeshStandardMaterial({ color: '#ee9fbd', roughness: .7 }),
      green2: new THREE.MeshStandardMaterial({ color: '#f6b6ce', roughness: .72 }),
      wood: new THREE.MeshStandardMaterial({ color: '#73617a', roughness: .8 }),
      metal: new THREE.MeshStandardMaterial({ color: '#d9dce2', metalness: .65, roughness: .24 }),
      black: new THREE.MeshStandardMaterial({ color: '#4a4655', roughness: .35 }),
      pink: new THREE.MeshStandardMaterial({ color: '#f20f92', roughness: .62 }),
      glass: new THREE.MeshStandardMaterial({ color: '#7ed2ea', roughness: .16, metalness: .1 })
    };
    kitchen = new THREE.Group(); kitchen.name = 'kitchen'; scene.add(kitchen);
    buildKitchen();
    raycaster = new THREE.Raycaster(); center = new THREE.Vector2(0, 0);
    applyRendererSize();
    bindEvents();
    setInterface(true);
    booted = true;
    bootStatus.hidden = true; bootRetry.hidden = true;
    last = performance.now(); running = true;
    requestAnimationFrame(loop);
  }
  function bootFailed() {
    bootStatus.textContent = '厨房加载失败，请点击重试或退出后重新打开。';
    bootRetry.hidden = false;
  }
  bootRetry.addEventListener('click', function () {
    bootRetry.hidden = true; bootStatus.textContent = '正在准备厨房…';
    try { boot(); } catch (e) { bootFailed(); }
  });
  try { boot(); } catch (e) { bootFailed(); }
}());
