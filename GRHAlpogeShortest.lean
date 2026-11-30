import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Toy model showing how the `setDiv` / `DV.hExpl6` / `LedPart.pt` / `h5`
loop interacts with Mathlib's `RiemannHypothesis`, with zero `sorry`s on the
strip-zero and `1 ≤ s.re` branches. -/

namespace GRHAlpogeShortest

abbrev StripZero : Type :=
  {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}

abbrev Word : Type := Option StripZero  -- `none` is the reference word

structure Div where
  h : Word → ℝ

structure D7 where
  div : Div

def setDiv (D : D7) (h : Word → ℝ) : D7 :=
  { D with div := { D.div with h := h } }

def DV.hExpl6 (_D : D7) : Word → ℝ
  | none => (1 : ℝ) / 2
  | some s => s.val.re

structure LedPart (D : D7) where
  geom : True

structure HeightData (D E : D7) where
  h_eq : ∀ u, E.div.h u = DV.hExpl6 D u

structure Pt (base : D7) where
  D : D7
  xa : HeightData base D

variable {D : D7}

def LedPart.ht (_p : LedPart D) : Word → ℝ := DV.hExpl6 D

def LedPart.pt (p : LedPart D) : Pt D where
  D := setDiv D p.ht
  xa := { h_eq := fun _ => rfl }

/-- Rewrite both sides via `xa.h_eq` and apply the row bound `h5`. -/
theorem comparison (P : Pt D)
    (h5 : ∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u') (u u' : Word) :
    P.D.div.h u ≤ P.D.div.h u' := by
  have hh := P.xa.h_eq
  rw [hh u, hh u']
  exact h5 u u'

/-- Strip-zero version of the toy loop: no `sorry`, standard axioms only. -/
theorem stripZerosOnLine (p : LedPart D)
    (h5 : ∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u')
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hs : riemannZeta s = 0) :
    s.re = 1 / 2 := by
  let u : Word := some ⟨s, h0, h1, hs⟩
  exact le_antisymm (comparison p.pt h5 u none) (comparison p.pt h5 none u)

/-- Rules out zeros of `riemannZeta` with `1 ≤ s.re` and `s ≠ 1` using Mathlib. -/
theorem no_zero_of_one_le_re {s : ℂ} (hs : riemannZeta s = 0)
    (hne : s ≠ 1) (hge1 : 1 ≤ s.re) : False :=
  riemannZeta_ne_zero_of_one_le_re hge1 hne hs

/-- Reverse direction: from Mathlib's `RiemannHypothesis`, extract `h5`. -/
theorem h5_of_rh (h : RiemannHypothesis) :
    ∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u' := by
  have hh : ∀ u, DV.hExpl6 D u = (1 / 2 : ℝ) := by
    intro u
    cases u with
    | none => rfl
    | some s =>
      have hnt : ¬∃ n : ℕ, s.val = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre : s.val.re = (-2 * ((n : ℂ) + 1)).re := congrArg Complex.re hn
        simp at hre
        linarith [s.property.1]
      have hne : s.val ≠ 1 := by
        intro h1
        have hre : s.val.re = 1 := by simp [h1]
        linarith [s.property.2.1]
      exact h s.val s.property.2.2 hnt hne
  intro u u'
  rw [hh u, hh u']

/-- Circular toy loop on strip zeros feeding a strip-line proof back in. -/
theorem stripLoopCircular (p : LedPart D)
    (h_loop : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hs : riemannZeta s = 0) :
    s.re = 1 / 2 := by
  have h5 : ∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u' := by
    intro u u'
    have hval : ∀ w : Word, DV.hExpl6 D w = (1 / 2 : ℝ)
      | none => rfl
      | some z => h_loop z.val z.property.1 z.property.2.1 z.property.2.2
    rw [hval u, hval u']
  exact stripZerosOnLine p h5 s h0 h1 hs

#check @RiemannHypothesis
#check @stripZerosOnLine
#check @no_zero_of_one_le_re
#check @h5_of_rh
#check @stripLoopCircular
#print axioms stripZerosOnLine
#print axioms no_zero_of_one_le_re
#print axioms h5_of_rh
#print axioms stripLoopCircular

end GRHAlpogeShortest
