-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Arith.Abundancy.McCormackZelinskyQuestion38

open scoped BigOperators

private theorem q38_pseudoperfect_multiple_of_six (k : ℕ) (hk : 0 < k) :
    q38Pseudoperfect (6 * k) := by
  refine ⟨{k, 2 * k, 3 * k}, ?_, ?_⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_properDivisors]
    refine ⟨⟨⟨6, by ring⟩, by omega⟩, ⟨⟨3, by ring⟩, by omega⟩,
      ⟨⟨2, by ring⟩, by omega⟩⟩
  · have hk₂ : k ≠ 2 * k := by omega
    have hk₃ : k ≠ 3 * k := by omega
    have h₂₃ : 2 * k ≠ 3 * k := by omega
    have hmem : k ∉ ({2 * k, 3 * k} : Finset ℕ) := by simp [hk₂, hk₃]
    have hmem' : 2 * k ∉ ({3 * k} : Finset ℕ) := by simp [h₂₃]
    rw [Finset.sum_insert hmem, Finset.sum_insert hmem', Finset.sum_singleton]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  obtain ⟨hpos, hset⟩ :=
    D5.S3.Arith.Abundancy.McCormackZelinskyQuestion38.result n
  refine ⟨hpos, ?_, hset⟩
  have h := q38_pseudoperfect_multiple_of_six (10 * 2 ^ n) (by positivity)
  have hN : 6 * (10 * 2 ^ n) = 60 * 2 ^ n := by ring
  exact hN ▸ h
