import Reference

open BehaviouralCongruence
namespace Reference

/-- The width policy sees the centre and supplied extent, never the test point.
The centre and test are translated by the action already defined in Reference. -/
def interval (width : Int → Int → Int) (r : Reading) : Prop :=
  r.centre - width r.centre r.gain ≤ r.test ∧ r.test ≤ r.centre + width r.centre r.gain

/-- Exact observational quotient of signed widths. Only empty intervals coalesce. -/
def equivalentWidth (u v : Int) : Prop := u = v ∨ (u < 0 ∧ v < 0)

/-- The criterion forces a width policy to be independent of the choice of origin,
up to the one unobservable distinction between negative widths. -/
theorem width_criterion (w : Int → Int → Int) :
    Safe (interval w) ↔ ∀ c c' h, equivalentWidth (w c h) (w c' h) := by
  rw [criterion]
  constructor
  · intro safe c c' h
    have a := safe (c - c') ⟨c, h, c + w c h⟩
    have b := safe (c - c') ⟨c, h, c + w c' h⟩
    have e : c - (c - c') = c' := by omega
    simp only [interval, shift, e] at a b
    unfold equivalentWidth
    omega
  · intro good d r
    have eq := good r.centre (r.centre - d) r.gain
    unfold equivalentWidth at eq
    simp only [interval, shift]
    omega

/-- Calibration at the zero centre fixes every nonnegative width at every centre.
No linearity, continuity or finite menu of candidate policies is assumed. -/
theorem forced_width (w : Int → Int → Int) (cal : ∀ h, w 0 h = h)
    (safe : Safe (interval w)) (c h : Int) (pos : 0 ≤ h) : w c h = h := by
  have eq := (width_criterion w).mp safe c 0 h
  rw [cal] at eq
  unfold equivalentWidth at eq
  omega

theorem extent_safe : Safe (interval fun _ h => h) :=
  (width_criterion _).mpr fun _ _ _ => Or.inl rfl

theorem point_unsafe : ¬ Safe (interval fun c _ => c) := by
  intro safe
  have bad := (width_criterion _).mp safe 0 1 0
  change equivalentWidth 0 1 at bad
  unfold equivalentWidth at bad
  omega

#print axioms width_criterion
#print axioms forced_width
#print axioms extent_safe
#print axioms point_unsafe
end Reference
