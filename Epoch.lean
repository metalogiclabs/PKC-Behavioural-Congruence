import Width
import PropertyKindCalculus.Paradigm.ClockedTime

open PropertyKindCalculus PropertyKindCalculus.Paradigm.Clocked
namespace Reference

/-- The same Reading now records a time, a duration and a test time. The frame
indices are erased only after the typed interval has checked the test clock. -/
theorem clock_observation {a : Frame} (c x : ClockedTime a Int) (h : Duration Int) :
    (c.about h).Mem x ↔ interval (fun _ g => g) ⟨c.value, h.magnitude, x.value⟩ := by
  rw [ClockedTime.mem_about]
  simp only [interval]
  omega

/-- PKC adds the target-minus-source offset. Reference.shift subtracts its argument. -/
theorem epoch {a b : Frame} (o : ClockOffset a b Int) (c x : ClockedTime a Int)
    (h : Duration Int) :
    (c.about h).Mem x ↔ ((ClockedTime.convert o c).about h).Mem (ClockedTime.convert o x) := by
  rw [clock_observation, clock_observation]
  have e := (criterion _).mp extent_safe (-o.d.magnitude) ⟨c.value, h.magnitude, x.value⟩
  have neg (z : Int) : z - -o.d.magnitude = z + o.d.magnitude := by omega
  simp only [shift, neg] at e
  rw [ClockedTime.value_convert, ClockedTime.value_convert]
  exact e

#print axioms epoch
end Reference
