module

public section

namespace C3eDual


@[expose] def SC : Nat := 100000000000000000000000000
@[expose] def SC2 : Nat := 1000000000000000000000000000000
@[expose] def cW1 : Nat := 16081466450610438
@[expose] def cW2 : Nat := 16088727277398987
@[expose] def cU : Nat := 250
@[expose] def cX1Hi : Nat := 81493571483561047279311294
@[expose] def cX2Hi : Nat := 81486041967332481247105923
@[expose] def cBW_nat : Nat := 10000000000000000

@[expose] def mulLo (a b : Nat) : Nat := (a * b) / SC
@[expose] def mulHi (a b : Nat) : Nat := (a * b + SC - 1) / SC
@[expose] def divLo (a b : Nat) : Nat := (a * SC) / b
@[expose] def divHi (a b : Nat) : Nat := (a * SC + b - 1) / b

@[expose] def cInv1mx2Hi : Nat := divHi SC (SC - cX2Hi)

@[expose] def BASE128 : Nat := 1 <<< 128
@[expose] def MASK128 : Nat := BASE128 - 1
@[expose] def getP (p i : Nat) : Nat := (p >>> (128 * i)) &&& MASK128
@[expose] def addP (p i v : Nat) : Nat := p + (v <<< (128 * i))

@[expose] def strictNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn n (f 0) (fun k => f (k + 1))

@[expose] def strictBool {α : Type} (b : Bool) (f : Bool → α) : α :=
  Bool.casesOn b (f false) (f true)

@[expose] def let2s {α : Type} (x : Nat × Nat) (f : Nat → Nat → α) : α :=
  Prod.casesOn x fun a b =>
    strictNat a fun a' => strictNat b fun b' => f a' b'

@[expose] def let3s {α : Type} (x : Nat × Nat × Bool) (f : Nat → Nat → Bool → α) : α :=
  Prod.casesOn x fun a r1 =>
    Prod.casesOn r1 fun b c =>
      strictNat a fun a' => strictNat b fun b' => strictBool c fun c' => f a' b' c'

@[expose] def let4s {α : Type} (x : Nat × Nat × Nat × Nat) (f : Nat → Nat → Nat → Nat → α) : α :=
  Prod.casesOn x fun a r1 =>
    Prod.casesOn r1 fun b r2 =>
      Prod.casesOn r2 fun c d =>
        strictNat a fun a' => strictNat b fun b' => strictNat c fun c' => strictNat d fun d' => f a' b' c' d'

@[expose] def let5s {α : Type} (x : Nat × Nat × Nat × Nat × Bool) (f : Nat → Nat → Nat → Nat → Bool → α) : α :=
  Prod.casesOn x fun a r1 =>
    Prod.casesOn r1 fun b r2 =>
      Prod.casesOn r2 fun c r3 =>
        Prod.casesOn r3 fun d e =>
          strictNat a fun a' => strictNat b fun b' => strictNat c fun c' => strictNat d fun d' => strictBool e fun e' => f a' b' c' d' e'

theorem strictNat_eq {α : Type} (n : Nat) (f : Nat → α) : strictNat n f = f n := by
  cases n <;> rfl

theorem strictBool_eq {α : Type} (b : Bool) (f : Bool → α) : strictBool b f = f b := by
  cases b <;> rfl

theorem let2s_eq {α : Type} (x : Nat × Nat) (f : Nat → Nat → α) :
    let2s x f = f x.1 x.2 := by
  cases x with | mk a b =>
    dsimp only [let2s]; rw [strictNat_eq, strictNat_eq]

theorem let3s_eq {α : Type} (x : Nat × Nat × Bool) (f : Nat → Nat → Bool → α) :
    let3s x f = f x.1 x.2.1 x.2.2 := by
  cases x with | mk a r1 =>
    cases r1 with | mk b c =>
      dsimp only [let3s]; rw [strictNat_eq, strictNat_eq, strictBool_eq]

theorem let4s_eq {α : Type} (x : Nat × Nat × Nat × Nat) (f : Nat → Nat → Nat → Nat → α) :
    let4s x f = f x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  cases x with | mk a r1 =>
    cases r1 with | mk b r2 =>
      cases r2 with | mk c d =>
        dsimp only [let4s]; rw [strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq]

theorem let5s_eq {α : Type} (x : Nat × Nat × Nat × Nat × Bool) (f : Nat → Nat → Nat → Nat → Bool → α) :
    let5s x f = f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  cases x with | mk a r1 =>
    cases r1 with | mk b r2 =>
      cases r2 with | mk c r3 =>
        cases r3 with | mk d e =>
          dsimp only [let5s]; rw [strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictBool_eq]


@[expose] def powPackStep (step : Nat → Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, cur, acc => (acc, cur)
  | rem + 1, idx, cur, acc =>
    strictNat (step cur) fun nxt =>
      powPackStep step rem (idx + 1) nxt (addP acc (idx + 1) nxt)

@[expose] def powPackBlocks (step : Nat → Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, cur, acc => (acc, cur)
  | blk + 1, idx, cur, acc =>
    let2s (powPackStep step 64 idx cur acc) fun acc' cur' =>
      powPackBlocks step blk (idx + 64) cur' acc'

@[expose] def buildPowPack (step : Nat → Nat) (n : Nat) : Nat :=
  let2s (powPackBlocks step (n / 64) 0 SC SC) fun acc cur =>
    (powPackStep step (n % 64) (64 * (n / 64)) cur acc).1

@[expose] def buildPowLo (base n : Nat) : Nat := buildPowPack (fun c => mulLo c base) n
@[expose] def buildPowHi (base n : Nat) : Nat := buildPowPack (fun c => mulHi c base) n


@[expose] def k1B (u : Nat) : Nat :=
  cond (Nat.ble 12 u) u
    (cond (Nat.beq u 0) 0
    (cond (Nat.beq u 1) 9
    (cond (Nat.beq u 2) 18
    (cond (Nat.beq u 3) 13
    (cond (Nat.beq u 6) 14
    (cond (Nat.beq u 7) 17
    (cond (Nat.beq u 11) 19 u)))))))

@[expose] def absD (a b : Nat) : Nat := cond (Nat.ble a b) (b - a) (a - b)

@[expose] def pick4S {α : Type} (v0 wa0 b0 v1 wa1 b1 vm1 wam1 bm1 vm2 wam2 bm2 : Nat)
    (k : Nat → Nat → Nat → α) : α :=
  strictNat b0 fun b0' => strictNat (wa0 + cW2 * b0') fun c0 =>
  strictNat b1 fun b1' => strictNat (wa1 + cW2 * b1') fun c1 =>
  strictNat bm1 fun bm1' => strictNat (wam1 + cW2 * bm1') fun cm1 =>
  strictNat bm2 fun bm2' => strictNat (wam2 + cW2 * bm2') fun cm2 =>
  Bool.casesOn (Nat.ble c0 c1)
    (Bool.casesOn (Nat.ble c1 cm1)
      (Bool.casesOn (Nat.ble cm1 cm2) (k vm2 bm2' cm2) (k vm1 bm1' cm1))
      (Bool.casesOn (Nat.ble c1 cm2) (k vm2 bm2' cm2) (k v1 b1' c1)))
    (Bool.casesOn (Nat.ble c0 cm1)
      (Bool.casesOn (Nat.ble cm1 cm2) (k vm2 bm2' cm2) (k vm1 bm1' cm1))
      (Bool.casesOn (Nat.ble c0 cm2) (k vm2 bm2' cm2) (k v0 b0' c0)))

@[expose] def stripStepF (x2p : Nat) (bw512 bw : Nat) (bkFlip : Bool)
    (v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 : Nat)
    (u0 wa0' u1 wa1' um1 wam1' um2 wam2' : Nat)
    (z1 z2 : Nat) :
    Nat → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, _, pA, pB, ok => (pA, pB, ok)
  | rem + 1, off, pA, pB, ok =>
    pick4S v0 wa0 (k1B (absD off z1))
           v1 wa1 (k1B (absD off (z1 + 71)))
           vm1 wam1 (k1B (absD (off + 71) z1))
           vm2 wam2 (k1B (absD (off + 142) z1)) fun vx1 bx1 cx1 =>
    pick4S u0 wa0' (k1B (absD off z2))
           u1 wa1' (k1B (absD off (z2 + 71)))
           um1 wam1' (k1B (absD (off + 71) z2))
           um2 wam2' (k1B (absD (off + 142) z2)) fun vx2 bx2 cx2 =>
    let lhs := cond bkFlip (cx2 + bw512) (cx1 + bw512)
    let rhs := cond bkFlip cx1 cx2
    Bool.casesOn (Nat.ble rhs lhs)
      (stripStepF x2p bw512 bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 rem (off + 1) pA pB false)
      (strictNat ((lhs - rhs) / bw) fun idx =>
       Bool.casesOn (Nat.ble idx 1023 && Nat.ble bx1 600 && Nat.ble bx2 600)
         (stripStepF x2p bw512 bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 rem (off + 1) pA pB false)
         (stripStepF x2p bw512 bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 rem (off + 1)
           (addP pA idx (mulHi vx1 (getP x2p bx1))) (addP pB idx (mulHi vx2 (getP x2p bx2))) ok))

@[expose] def stripBlkF (x2p : Nat) (bw512 bw : Nat) (bkFlip : Bool)
    (v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 : Nat)
    (u0 wa0' u1 wa1' um1 wam1' um2 wam2' : Nat)
    (z1 z2 : Nat) :
    Nat → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, _, pA, pB, ok => (pA, pB, ok)
  | blk + 1, off, pA, pB, ok =>
    let3s (stripStepF x2p bw512 bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 64 off pA pB ok)
      fun pA' pB' ok' =>
        stripBlkF x2p bw512 bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 blk (off + 64) pA' pB' ok'

@[expose] def stripRowF (x2p : Nat) (bw512 bw : Nat) (bkFlip : Bool)
    (v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 : Nat)
    (u0 wa0' u1 wa1' um1 wam1' um2 wam2' : Nat)
    (z1 z2 n : Nat) (pA pB : Nat) (ok : Bool) : Nat × Nat × Bool :=
  let3s (stripBlkF x2p bw512 bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 (n / 64) 0 pA pB ok)
    fun pA1 pB1 ok1 =>
      stripStepF x2p bw512 bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 (n % 64) (64 * (n / 64)) pA1 pB1 ok1

@[expose] def cDHiIntB (r : Nat) : Nat × Int :=
  let a0 := k1B r; let s0 : Int := 0; let c0 : Int := (cW1 * a0 : Nat)
  let a1 := k1B (r + 72); let s1 : Int := -71; let c1 : Int := ((cW1 * a1 : Nat) : Int) - 71 * (cW2 : Int)
  let am1 := k1B (absD r 72); let sm1 : Int := 71; let cm1 : Int := ((cW1 * am1 : Nat) : Int) + 71 * (cW2 : Int)
  let am2 := k1B (absD r 144); let sm2 : Int := 142; let cm2 : Int := ((cW1 * am2 : Nat) : Int) + 142 * (cW2 : Int)
  let p1 := if c1 < c0 then (a1, s1, c1) else (a0, s0, c0)
  let p2 := if cm1 < p1.2.2 then (am1, sm1, cm1) else p1
  let p3 := if cm2 < p2.2.2 then (am2, sm2, cm2) else p2
  (p3.1, p3.2.1)

@[expose] def cDLoIntB (r : Nat) : Nat × Int :=
  let a0 := k1B r; let s0 : Int := 0; let c0 : Int := (cW1 * a0 : Nat)
  let a1 := k1B (r + 72); let s1 : Int := 71; let c1 : Int := ((cW1 * a1 : Nat) : Int) + 71 * (cW2 : Int)
  let am1 := k1B (absD r 72); let sm1 : Int := -71; let cm1 : Int := ((cW1 * am1 : Nat) : Int) - 71 * (cW2 : Int)
  let am2 := k1B (absD r 144); let sm2 : Int := -142; let cm2 : Int := ((cW1 * am2 : Nat) : Int) - 142 * (cW2 : Int)
  let p1 := if c1 < c0 then (a1, s1, c1) else (a0, s0, c0)
  let p2 := if cm1 < p1.2.2 then (am1, sm1, cm1) else p1
  let p3 := if cm2 < p2.2.2 then (am2, sm2, cm2) else p2
  (p3.1, p3.2.1)

@[expose] def stripOneRF (x1p x2p inv1mx2 : Nat) (sr : Nat) (sq Qlo Qhi : Int) (bw : Nat) (bkFlip : Bool)
    (r : Nat) (pA pB : Nat) (ok : Bool) : Nat × Nat × Bool :=
  let r2 := (r + sr) % 72
  let dq : Int := if 72 ≤ r + sr then sq + 71 else sq
  let n := (Qhi + Qlo - 1).toNat
  let z1 := (Qlo - 1).toNat
  let z2 := (Qlo - 1 - dq).toNat
  strictNat (k1B r) fun a0 =>
  strictNat (k1B (r + 72)) fun a1 =>
  strictNat (k1B (absD r 72)) fun am1 =>
  strictNat (k1B (absD r 144)) fun am2 =>
  strictNat (getP x1p a0) fun v0 => strictNat (cW1 * a0) fun wa0 =>
  strictNat (getP x1p a1) fun v1 => strictNat (cW1 * a1) fun wa1 =>
  strictNat (getP x1p am1) fun vm1 => strictNat (cW1 * am1) fun wam1 =>
  strictNat (getP x1p am2) fun vm2 => strictNat (cW1 * am2) fun wam2 =>
  strictNat (k1B r2) fun a0' =>
  strictNat (k1B (r2 + 72)) fun a1' =>
  strictNat (k1B (absD r2 72)) fun am1' =>
  strictNat (k1B (absD r2 144)) fun am2' =>
  strictNat (getP x1p a0') fun u0 => strictNat (cW1 * a0') fun wa0' =>
  strictNat (getP x1p a1') fun u1 => strictNat (cW1 * a1') fun wa1' =>
  strictNat (getP x1p am1') fun um1 => strictNat (cW1 * am1') fun wam1' =>
  strictNat (getP x1p am2') fun um2 => strictNat (cW1 * am2') fun wam2' =>
  let3s (stripRowF x2p (512 * bw) bw bkFlip v0 wa0 v1 wa1 vm1 wam1 vm2 wam2 u0 wa0' u1 wa1' um1 wam1' um2 wam2' z1 z2 n pA pB ok)
    fun aM bM okM =>
      let hi1 := cDHiIntB r
      let hi2 := cDHiIntB r2
      let c1hi : Int := ((cW1 * hi1.1 : Nat) : Int) + (cW2 : Int) * hi1.2
      let c2hi : Int := ((cW1 * hi2.1 : Nat) : Int) + (cW2 : Int) * hi2.2
      let d_hi : Int := c1hi - c2hi - (cW2 : Int) * dq
      let bk_hi : Int := (if bkFlip then -d_hi else d_hi) / (bw : Int)
      let q1hi : Int := Qhi + hi1.2
      let q2hi : Int := Qhi + dq + hi2.2
      let lo1 := cDLoIntB r
      let lo2 := cDLoIntB r2
      let c1lo : Int := ((cW1 * lo1.1 : Nat) : Int) + (cW2 : Int) * lo1.2
      let c2lo : Int := ((cW1 * lo2.1 : Nat) : Int) + (cW2 : Int) * lo2.2
      let d_lo : Int := c1lo - c2lo + (cW2 : Int) * dq
      let bk_lo : Int := (if bkFlip then -d_lo else d_lo) / (bw : Int)
      let q1lo : Int := Qlo + lo1.2
      let q2lo : Int := Qlo - dq + lo2.2
      if -512 ≤ bk_hi ∧ bk_hi < 512 ∧ hi1.1 ≤ 220 ∧ 0 ≤ q1hi ∧ q1hi ≤ 600 ∧
          hi2.1 ≤ 220 ∧ 0 ≤ q2hi ∧ q2hi ≤ 600 ∧
         -512 ≤ bk_lo ∧ bk_lo < 512 ∧ lo1.1 ≤ 220 ∧ 0 ≤ q1lo ∧ q1lo ≤ 600 ∧
          lo2.1 ≤ 220 ∧ 0 ≤ q2lo ∧ q2lo ≤ 600 then
        let idxHi := (bk_hi + 512).toNat
        let vaHi := mulHi (getP x1p hi1.1) (mulHi (getP x2p q1hi.toNat) inv1mx2)
        let vbHi := mulHi (getP x1p hi2.1) (mulHi (getP x2p q2hi.toNat) inv1mx2)
        let idxLo := (bk_lo + 512).toNat
        let vaLo := mulHi (getP x1p lo1.1) (mulHi (getP x2p q1lo.toNat) inv1mx2)
        let vbLo := mulHi (getP x1p lo2.1) (mulHi (getP x2p q2lo.toNat) inv1mx2)
        (addP (addP aM idxHi vaHi) idxLo vaLo,
         addP (addP bM idxHi vbHi) idxLo vbLo,
         okM)
      else
        (aM, bM, false)

@[expose] def stripChunkF (x1p x2p inv1mx2 : Nat) (sr : Nat) (sq Qlo Qhi : Int) (bw : Nat) (bkFlip : Bool) :
    Nat → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, _, pA, pB, ok => (pA, pB, ok)
  | rem + 1, r, pA, pB, ok =>
    let3s (stripOneRF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip r pA pB ok) fun pA' pB' ok' =>
      stripChunkF x1p x2p inv1mx2 sr sq Qlo Qhi bw bkFlip rem (r + 1) pA' pB' ok'

@[expose] def packPairList : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (i, v) :: rest, acc => strictNat (addP acc i v) fun acc' => packPairList rest acc'

@[expose] def packChunksAux : List (List (Nat × Nat)) → Nat → Nat
  | [], acc => acc
  | ch :: rest, acc => strictNat (packPairList ch acc) fun acc' => packChunksAux rest acc'

@[expose] def packChunks (chunks : List (List (Nat × Nat))) : Nat :=
  packChunksAux chunks 0

@[expose] def checkStripChunk (sr : Nat) (sq Qlo Qhi : Int) (bw : Nat) (bkFlip : Bool)
    (r0 n : Nat) (dataA dataB : List (List (Nat × Nat))) : Bool :=
  strictNat (buildPowHi cX1Hi 220) fun x1p =>
  strictNat (buildPowHi cX2Hi 600) fun x2p =>
  let3s (stripChunkF x1p x2p cInv1mx2Hi sr sq Qlo Qhi bw bkFlip n r0 0 0 true) fun pA pB ok =>
  strictNat (packChunks dataA) fun qA =>
  strictNat (packChunks dataB) fun qB =>
    ok && Nat.beq pA qA && Nat.beq pB qB

end C3eDual

end
