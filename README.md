# When does a reference change preserve an interval verdict?

Heath Sanchez · Metalogic Labs

This standalone Lean 4.37.1 package applies the [August behavioural congruence theorem](https://github.com/heathsanchez/Minimal-Sufficient-Interface/blob/2a08aa3c/lean/BehaviouralCongruence.lean) to [PKC #164](https://github.com/nasa-jpl/PropertyKindCalculus/issues/164) using the typed API from [#170](https://github.com/nasa-jpl/PropertyKindCalculus/pull/170). Both dependencies and all transitive revisions are fixed in `lakefile.toml` and `lake-manifest.json`. The PKC dependency is the [merged NASA/JPL #170 commit `b372bb4d`](https://github.com/nasa-jpl/PropertyKindCalculus/commit/b372bb4dbb279420d4bb9f5b35853e2bc5cc2acf), not a fork. Run these commands in this directory with elan and Git installed.

```sh
lake build
lake env lean Reference.lean
lake env lean Dependency.lean
lake env lean Width.lean
lake env leanchecker --fresh Reference
lake env leanchecker --fresh Width
```

## The missing premise

Write a reading as (centre, gain, test). Changing the reference subtracts the same integer d from centre and test and leaves gain unchanged. Two readings represent the same case when their gains and their test-minus-centre differences agree. This relation is stable under every further shift. It is fixed before the choice of observation.

[Reference.lean](Reference.lean) proves `criterion` for **any** proposition-valued verdict. Every shift preserves the verdict if and only if the proposed relation is contained in behavioural equivalence. In one direction, any related pair is connected by the difference of its centres. Apply `greatest_invariant` to upgrade agreement now to agreement after every continuation. In the other direction, observe at the identity.

For PKC, `now` proves present agreement by expanding `LevelKind.mem_about` and using integer arithmetic. This is the domain-specific fact the August theorem needs. `repaired` uses maximality, `issue164` extracts shift invariance and `typed` gives the result for PKC quantities with distinct reference labels. The proof never invokes PKC's completed `about_ref_free` theorem. Since each reading and its shift are `Same`, `now` alone already gives all-shifts invariance in one step. The proof uses the August theorem, but the result does not require it. Its contribution here is the general criterion and the interpretation of the defect as a lost future distinction.

## Why the paired experiment matters

`zero_only` holds for every verdict. In the historical centre-as-width calculation, centre 30 and test 50 give membership in [0,60]. Subtract 30 from both readings and test 20 lies outside [0,0]. The gain in the repaired query stays 30. The two test levels 50 and 30 agree under the defective verdict initially and disagree after the shift (`lost_future`).

The negative control models the old endpoint formula for the paper's example. It does not invoke the removed API. The proof concerns exact integer translations, excluding floating-point conversion and changes of scale. It supplies a retrospective derivation. Neither the original experiment nor the repair needed to import the August file.

Nicolas Rouquette proposed the explicit action and observation instantiation and developed the paired experiment with Heath Sanchez. AI-assisted implementation. The MIT licence covers this demonstration. Dependencies retain their respective terms.

## General width requirement

[Width.lean](Width.lean) derives the existing symmetric-integer-interval result from `Reference.criterion`. For a width policy of centre and supplied extent, independence under all translations is equivalent to agreement of the widths at every origin, except that all strictly negative widths produce the same empty interval. Calibration at zero forces each nonnegative width to equal the supplied extent. This establishes necessity and sufficiency within the stated exact-integer, fixed-unit model, not arbitrary interval representations or floating-point arithmetic. Nicolas proposed the general repair and supplied the clock counterexample; the proof gives a retrospective derivation of the requirement.

The separately checked [typed epoch experiment](https://github.com/metalogiclabs/PKC-Behavioural-Congruence/tree/c81a798dba2936e4bd278179862ce5861cd7e301) uses an earlier follow-up candidate API, not the merged #170 level API. It remains separately pinned pending upstream integration. No claim of a merged clock repair is made here.
