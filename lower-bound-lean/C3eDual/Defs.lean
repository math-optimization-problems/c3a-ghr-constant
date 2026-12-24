module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
import C3eDual.StripB2
import C3eDual.StripT1

public section

namespace C3eDual

open scoped BigOperators

@[expose] def isGap (n : ℕ) : Bool :=
  n == 1 || n == 2 || n == 3 || n == 6 || n == 7 || n == 11

theorem isGap_def (n : ℕ) :
    isGap n = (n == 1 || n == 2 || n == 3 || n == 6 || n == 7 || n == 11) := by rfl

@[expose] def k1Inf (d : ℤ) : ℕ :=
  match d.natAbs with
  | 1 => 9
  | 2 => 18
  | 3 => 13
  | 6 => 14
  | 7 => 17
  | 11 => 19
  | a => a

theorem k1Inf_def (d : ℤ) :
    k1Inf d = (match d.natAbs with
      | 1 => 9 | 2 => 18 | 3 => 13 | 6 => 14 | 7 => 17 | 11 => 19 | a => a) := by rfl

def paramU : ℕ := 250
def paramA1 : ℕ := 71
def paramB1 : ℕ := 72
def paramW1 : ℕ := 16081466450610438
def paramW2 : ℕ := 16088727277398987
def paramA : ℕ := 14149
def paramB : ℕ := 14184
def paramL : ℕ := 64
def paramRNum : ℕ := 1272558363897332140
def paramRDen : ℕ := 1000000000000000000

theorem paramU_def : paramU = 250 := by rfl
theorem paramA1_def : paramA1 = 71 := by rfl
theorem paramB1_def : paramB1 = 72 := by rfl
theorem paramW1_def : paramW1 = 16081466450610438 := by rfl
theorem paramW2_def : paramW2 = 16088727277398987 := by rfl
theorem paramA_def : paramA = 14149 := by rfl
theorem paramB_def : paramB = 14184 := by rfl
theorem paramL_def : paramL = 64 := by rfl
theorem paramRNum_def : paramRNum = 1272558363897332140 := by rfl
theorem paramRDen_def : paramRDen = 1000000000000000000 := by rfl

def S0Finset (U : ℕ) : Finset ℕ :=
  (Finset.range (U + 1)).filter (fun n => !isGap n)

theorem S0Finset_def (U : ℕ) :
    S0Finset U = (Finset.range (U + 1)).filter (fun n => !isGap n) := by rfl

def M1Finset (U : ℕ) : Finset ℤ :=
  (S0Finset U ×ˢ S0Finset U).image (fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2)

theorem M1Finset_def (U : ℕ) :
    M1Finset U = (S0Finset U ×ˢ S0Finset U).image
      (fun p => (paramA1 : ℤ) * p.1 + (paramB1 : ℤ) * p.2) := by rfl

def geomWeight (A B L i : ℕ) : ℤ :=
  (A : ℤ) ^ (L - 1 - i) * (B : ℤ) ^ i

theorem geomWeight_def (A B L i : ℕ) :
    geomWeight A B L i = (A : ℤ) ^ (L - 1 - i) * (B : ℤ) ^ i := by rfl

def geomProj (A B L : ℕ) (x : Fin L → ℤ) : ℤ :=
  ∑ i : Fin L, geomWeight A B L i.val * x i

theorem geomProj_def (A B L : ℕ) (x : Fin L → ℤ) :
    geomProj A B L x = ∑ i : Fin L, geomWeight A B L i.val * x i := by rfl

def baseQProj (Q : ℤ) {N : ℕ} (v : Fin N → ℤ) : ℤ :=
  ∑ j : Fin N, v j * Q ^ j.val

theorem baseQProj_def (Q : ℤ) {N : ℕ} (v : Fin N → ℤ) :
    baseQProj Q v = ∑ j : Fin N, v j * Q ^ j.val := by rfl

end C3eDual

end
