import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic

/-! Toy reduction of the height assignment in SetUnipotentTranslate.lean.
The original names setDiv, DV.hExpl6, LedPart.ht, LedPart.pt, xa and h_eq
mark corresponding steps. The word type, row formula and h5 below are toy
definitions chosen to expose the logical dependency on the zero target.
Unused original data and transport fields are omitted. -/
noncomputable section

namespace GRHAlpogeShortest

variable (zeta : ℂ → ℂ)

def RH_Target : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → zeta s = 0 → s.re = (1 / 2 : ℝ)

abbrev StripZero := {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ zeta s = 0}
abbrev Word := Option (StripZero zeta)  -- none is the reference word

structure Div where
  h : Word zeta → ℝ

structure D7 where
  div : Div zeta

variable {zeta}

def setDiv (D : D7 zeta) (h : Word zeta → ℝ) : D7 zeta :=
  { D with div := { D.div with h := h } }

def DV.hExpl6 (_D : D7 zeta) : Word zeta → ℝ
  | none => 1 / 2
  | some s => s.val.re

structure LedPart (D : D7 zeta) where
  geom : True

structure HeightData (D E : D7 zeta) where
  h_eq : ∀ u, E.div.h u = DV.hExpl6 D u

structure Pt (base : D7 zeta) where
  D : D7 zeta
  xa : HeightData base D

variable {D : D7 zeta}

def LedPart.ht (_p : LedPart D) := DV.hExpl6 D

def LedPart.pt (p : LedPart D) : Pt D where
  D := setDiv D p.ht
  xa := { h_eq := fun _ => rfl }

/-- Rewrite at two potentially different words, then apply the row bound. -/
theorem comparison (P : Pt D)
    (h5 : ∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u') (u u' : Word zeta) :
    P.D.div.h u ≤ P.D.div.h u' := by
  have hh := P.xa.h_eq
  rw [hh u, hh u']
  exact h5 u u'

theorem rhOfAll (p : LedPart D)
    (h5 : ∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u') : RH_Target zeta := by
  intro s h0 h1 hz
  let u : Word zeta := some ⟨s, h0, h1, hz⟩
  exact le_antisymm (comparison p.pt h5 u none) (comparison p.pt h5 none u)

/-- Audit the toy premise in the reverse direction, word by word. -/
theorem h5_of_rh (h : RH_Target zeta) :
    ∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u' := by
  have hh : ∀ u, DV.hExpl6 D u = (1 / 2 : ℝ) := by
    intro u
    cases u with
    | none => rfl
    | some s => exact h s.val s.property.1 s.property.2.1 s.property.2.2
  intro u u'
  rw [hh u, hh u']

theorem h5_iff_rh :
    (∀ u u', DV.hExpl6 D u ≤ DV.hExpl6 D u') ↔ RH_Target zeta :=
  ⟨rhOfAll (D := D) ⟨trivial⟩, h5_of_rh⟩

theorem rhOfAll_circular (D : D7 zeta) (h_loop : RH_Target zeta) : RH_Target zeta :=
  rhOfAll (D := D) ⟨trivial⟩ (h5_of_rh h_loop)

#check @rhOfAll
#print axioms rhOfAll_circular
#print axioms h5_iff_rh

end GRHAlpogeShortest
