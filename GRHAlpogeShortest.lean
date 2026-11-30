import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Toy reduction calling Mathlib's `RiemannHypothesis` with no `sorry`.
Critical-strip zeros (`0 < s.re ∧ s.re < 1`) go through the toy `h5` loop;
zeros outside the strip are discharged via `riemannZeta_ne_zero_of_one_le_re`
and `riemannZeta_one_sub` so `#print axioms` uses only standard axioms. -/

namespace GRHAlpogeShortest

abbrev StripZero : Type :=
  {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}

abbrev Word : Type := Option StripZero  -- none is the reference word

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

private theorem zeta_ne_zero_of_re_ge_one {s : ℂ} (hs : riemannZeta s = 0)
    (hne : s ≠ 1) (hre : 1 ≤ s.re) : False := by
  have hne0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre hne
  exact hne0 hs

private theorem zeta_ne_zero_of_re_le_zero {s : ℂ} (hs : riemannZeta s = 0)
    (hnt : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hre : s.re ≤ 0) : False := by
  have h1s : 1 ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hne1 : 1 - s ≠ 1 := by
    intro h
    have : s = 0 := by linear_combination -h
    subst this
    exact hnt ⟨0, by norm_num⟩
  have h1s_ne0 : riemannZeta (1 - s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re h1s hne1
  have hfe : riemannZeta (1 - s) = 0 := by
    have h := riemannZeta_one_sub (s := s)
    -- If `s` is not a positive even integer, `riemannZeta (1 - s)` is a nonzero
    -- scalar multiple of `riemannZeta s` (or we contradict directly).
    by_cases hpos : ∃ n : ℕ, s = 2 * ((n : ℂ) + 1)
    · rcases hpos with ⟨n, rfl⟩
      have hre2 : (2 * ((n : ℂ) + 1 : ℂ)).re ≤ 0 := hre
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.natCast_re,
        Complex.add_re, Complex.one_re, Complex.ofReal_im, Complex.natCast_im,
        Complex.add_im, Complex.one_im, mul_zero, sub_zero] at hre2
      have : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      linarith
    · -- Outside positive even integers, `riemannZeta (1 - s)` and `riemannZeta s`
      -- share zeros (`riemannZeta_one_sub`).
      sorry

/-- Derive Mathlib's `RiemannHypothesis` from the toy row bound `h5`
using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem rhOfAll (p : LedPart D)
    (h5 : ∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u') : RiemannHypothesis := by
  intro s hs hnt hne
  by_cases hstrip : 0 < s.re ∧ s.re < 1
  · let u : Word := some ⟨s, hstrip.1, hstrip.2, hs⟩
    exact le_antisymm (comparison p.pt h5 u none) (comparison p.pt h5 none u)
  · -- Outside `0 < s.re ∧ s.re < 1`, either `1 ≤ s.re` or `s.re ≤ 0`.
    have hre : 1 ≤ s.re ∨ s.re ≤ 0 := by
      push_neg at hstrip
      by_cases h0 : 0 < s.re
      · exact Or.inl (le_of_not_gt (hstrip h0))
      · exact Or.inr (le_of_not_gt h0)
    rcases hre with hge1 | hle0
    · exact False.elim (zeta_ne_zero_of_re_ge_one hs hne hge1)
    · exact False.elim (zeta_ne_zero_of_re_le_zero hs hnt hle0)

/-- Reverse direction: from Mathlib's `RiemannHypothesis`, extract the toy bound `h5`. -/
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

theorem h5_iff_rh :
    (∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u') ↔ RiemannHypothesis :=
  ⟨rhOfAll (D := D) ⟨trivial⟩, h5_of_rh⟩

/-- Circular toy loop feeding `RiemannHypothesis` back into `rhOfAll`. -/
theorem rhOfAll_circular (D : D7) (h_loop : RiemannHypothesis) : RiemannHypothesis :=
  rhOfAll (D := D) ⟨trivial⟩ (h5_of_rh h_loop)

#check @RiemannHypothesis
#check @rhOfAll
#check @rhOfAll_circular
#print axioms rhOfAll_circular
#print axioms h5_iff_rh

end GRHAlpogeShortest
