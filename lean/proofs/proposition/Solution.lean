import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def wuWitnesses : List (ℕ × ℕ × List ℕ) :=
  [ (2, 2, [1, 0]),
    (19, 3, [2, 0, 1]),
    (75, 4, [1, 0, 2, 3]),
    (99, 4, [1, 2, 0, 3]),
    (108, 4, [1, 2, 3, 0]),
    (135, 4, [2, 0, 1, 3]),
    (228, 4, [3, 2, 1, 0]),
    (2102, 5, [3, 1, 4, 0, 2]),
    (8525, 6, [1, 0, 3, 2, 4, 5]),
    (10535, 6, [1, 2, 0, 4, 3, 5]),
    (13685, 6, [1, 4, 3, 2, 0, 5]),
    (13710, 6, [1, 4, 3, 2, 5, 0]),
    (26075, 6, [3, 2, 0, 4, 1, 5]),
    (31835, 6, [4, 0, 3, 2, 1, 5]),
    (44790, 6, [5, 4, 3, 2, 1, 0]),
    (203367, 7, [1, 5, 0, 4, 6, 2, 3]),
    (247215, 7, [2, 0, 4, 6, 5, 1, 3]),
    (477543, 7, [4, 0, 2, 6, 1, 5, 3]),
    (518703, 7, [4, 2, 6, 0, 1, 5, 3]),
    (576495, 7, [4, 6, 2, 0, 5, 1, 3]),
    (620343, 7, [5, 1, 6, 2, 4, 0, 3]),
    (743823, 7, [6, 2, 1, 5, 4, 0, 3]),
    (3850399, 8, [1, 6, 5, 4, 0, 2, 3, 7]),
    (6996535, 8, [3, 2, 5, 4, 1, 0, 6, 7]),
    (6996871, 8, [3, 2, 5, 4, 1, 6, 0, 7]),
    (6996920, 8, [3, 2, 5, 4, 1, 6, 7, 0]),
    (7375543, 8, [3, 4, 1, 0, 5, 2, 6, 7]),
    (8947631, 8, [4, 2, 1, 0, 3, 6, 5, 7]),
    (11128712, 8, [5, 2, 3, 4, 7, 6, 1, 0]),
    (12306056, 8, [5, 6, 7, 4, 3, 2, 1, 0]),
    (78473956, 9, [1, 7, 3, 5, 8, 6, 0, 2, 4]),
    (89789620, 9, [2, 0, 6, 8, 5, 3, 1, 7, 4]),
    (156414388, 9, [3, 5, 6, 2, 8, 0, 1, 7, 4]),
    (222029284, 9, [5, 1, 3, 7, 0, 6, 8, 2, 4]),
    (306600196, 9, [7, 1, 0, 8, 2, 6, 3, 5, 4]) ]

private def checkPerm : List ℕ → List ℕ → Bool
  | [], r => r.isEmpty
  | d :: t, r => r.contains d && checkPerm t (r.erase d)

private lemma checkPerm_sound : ∀ l r : List ℕ, checkPerm l r = true → l.Perm r
  | [], r, h => by
    cases r with
    | nil => exact List.Perm.nil
    | cons _ _ => simp [checkPerm] at h
  | d :: t, r, h => by
    simp only [checkPerm, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    rcases h with ⟨hd, ht⟩
    have ih := checkPerm_sound t (r.erase d) ht
    exact (List.Perm.cons d ih).trans (List.perm_cons_erase hd).symm

private def checkWu (m b : ℕ) (ds : List ℕ) : Bool :=
  (2 ≤ b) &&
  checkPerm ds (List.range b) &&
  (ds.head? != some 0) &&
  ((List.range' 1 (b - 1)).all fun i => wuPrefixValue b ds i % i == 0) &&
  (m == wuPrefixValue b ds b)

private lemma checkWu_sound {m b : ℕ} {ds : List ℕ} (h : checkWu m b ds = true) :
    isWuNumber m := by
  simp only [checkWu, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hb, hperm⟩, hhead⟩, hdiv⟩, hm⟩
  refine ⟨b, ds, ⟨hb, checkPerm_sound ds (List.range b) hperm, hhead, ?_⟩, hm⟩
  intro i hi1 hi2
  have hmem : i ∈ List.range' 1 (b - 1) := by
    rw [List.mem_range']
    exact ⟨i - 1, by omega, by omega⟩
  exact Nat.dvd_of_mod_eq_zero (hdiv i hmem)

private lemma wuWitnesses_valid :
    wuWitnesses.all (fun w => checkWu w.1 w.2.1 w.2.2) = true := by
  decide

private lemma wuWitnesses_fst :
    wuWitnesses.map Prod.fst = wuInitial := by
  decide

private lemma mem_wuInitial_imp_isWuNumber {m : ℕ} (hm : m ∈ wuInitial) :
    isWuNumber m := by
  rw [← wuWitnesses_fst, List.mem_map] at hm
  rcases hm with ⟨w, hw, rfl⟩
  have hcheck : checkWu w.1 w.2.1 w.2.2 = true :=
    List.all_eq_true.mp wuWitnesses_valid w hw
  exact checkWu_sound hcheck

private lemma ofDigits_append_singleton (b : ℕ) (l : List ℕ) (d : ℕ) :
    Nat.ofDigits b (l ++ [d]) = Nat.ofDigits b l + b ^ l.length * d := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, pow_succ, Nat.cast_id]
    ring

private lemma base_le_nine {m b : ℕ} {ds : List ℕ}
    (hm : m ≤ 306600196) (hw : wuDigits b ds) (heq : m = wuPrefixValue b ds b) :
    b ≤ 9 := by
  rcases hw with ⟨hb, hperm, hhead, _⟩
  have hlen : ds.length = b := by
    simpa [List.length_range] using hperm.length_eq
  cases ds with
  | nil => simp at hlen; omega
  | cons d0 rest =>
    have hd0 : 1 ≤ d0 := by
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhead
      omega
    have htake : (d0 :: rest).take b = d0 :: rest := List.take_of_length_le (by omega)
    have hval : wuPrefixValue b (d0 :: rest) b =
        Nat.ofDigits b rest.reverse + b ^ rest.length * d0 := by
      simp only [wuPrefixValue, htake, List.reverse_cons]
      rw [ofDigits_append_singleton, List.length_reverse]
    have hrest : rest.length = b - 1 := by simp at hlen; omega
    have hpow : b ^ (b - 1) ≤ m := by
      rw [heq, hval, hrest]
      calc b ^ (b - 1) = b ^ (b - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ b ^ (b - 1) * d0 := Nat.mul_le_mul_left _ hd0
        _ ≤ Nat.ofDigits b rest.reverse + b ^ (b - 1) * d0 := Nat.le_add_left _ _
    by_contra hgt
    push Not at hgt
    have h10 : 10 ≤ b := by omega
    have h9 : 9 ≤ b - 1 := by omega
    have hbig : 10 ^ 9 ≤ b ^ (b - 1) := by
      calc 10 ^ 9 ≤ 10 ^ (b - 1) := Nat.pow_le_pow_right (by omega) h9
        _ ≤ b ^ (b - 1) := Nat.pow_le_pow_left h10 (b - 1)
    omega

private def wuBacktrack (b : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, val, _ => [val]
  | k + 1, val, rem =>
    let i := b - k
    rem.flatMap fun d =>
      if i = 1 ∧ d = 0 then []
      else
        let nv := val * b + d
        if i < b ∧ nv % i ≠ 0 then []
        else wuBacktrack b k nv (rem.erase d)

private lemma wuBacktrack_complete (b : ℕ) :
    ∀ (k : ℕ) (pref suf rem : List ℕ) (val : ℕ),
      (pref ++ suf).length = b →
      suf.length = k →
      val = Nat.ofDigits b pref.reverse →
      suf.Perm rem →
      (pref = [] → suf.head? ≠ some 0) →
      (∀ j : ℕ, pref.length < j → j ≤ b - 1 →
        j ∣ Nat.ofDigits b ((pref ++ suf).take j).reverse) →
      Nat.ofDigits b (pref ++ suf).reverse ∈ wuBacktrack b k val rem := by
  intro k
  induction k with
  | zero =>
    intro pref suf rem val _ hsuf hval _ _ _
    cases suf with
    | nil =>
      simp only [List.append_nil, wuBacktrack, List.mem_singleton]
      exact hval.symm
    | cons _ _ => simp at hsuf
  | succ k ih =>
    intro pref suf rem val hlen hsuf hval hperm hhead hdiv
    cases suf with
    | nil => simp at hsuf
    | cons d suf' =>
      have hsuf' : suf'.length = k := by simpa using hsuf
      have hplen : pref.length + (k + 1) = b := by
        simpa [List.length_append, hsuf'] using hlen
      have hi : b - k = pref.length + 1 := by omega
      have hd_mem : d ∈ rem := hperm.subset (List.mem_cons_self)
      have hperm' : suf'.Perm (rem.erase d) := by
        have h1 : (d :: suf').Perm (d :: rem.erase d) :=
          hperm.trans (List.perm_cons_erase hd_mem)
        exact h1.cons_inv
      have hnot0 : ¬ (b - k = 1 ∧ d = 0) := by
        rintro ⟨hi1, rfl⟩
        have hp0 : pref.length = 0 := by omega
        have hpnil : pref = [] := List.eq_nil_of_length_eq_zero hp0
        exact hhead hpnil (by simp)
      have hnv : val * b + d = Nat.ofDigits b (pref ++ [d]).reverse := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
          Nat.ofDigits, hval]
        simp only [Nat.cast_id]
        ring
      have htake_eq : (pref ++ d :: suf').take (pref.length + 1) = pref ++ [d] := by
        have heq1 : pref ++ d :: suf' = (pref ++ [d]) ++ suf' := by simp
        rw [heq1, List.take_left' (by simp)]
      have hnotdiv : ¬ (b - k < b ∧ (val * b + d) % (b - k) ≠ 0) := by
        rintro ⟨hlt, hmod⟩
        have hdvd : (b - k) ∣ Nat.ofDigits b ((pref ++ d :: suf').take (b - k)).reverse :=
          hdiv (b - k) (by omega) (by omega)
        rw [hi, htake_eq, ← hnv, ← hi] at hdvd
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      have heq_list : pref ++ d :: suf' = (pref ++ [d]) ++ suf' := by simp
      have hih := ih (pref ++ [d]) suf' (rem.erase d) (val * b + d)
        (by rw [← heq_list]; exact hlen)
        hsuf'
        hnv
        hperm'
        (by intro hnil; simp at hnil)
        (by
          intro j hj1 hj2
          rw [← heq_list]
          exact hdiv j (by simp at hj1; omega) hj2)
      rw [← heq_list] at hih
      simp only [wuBacktrack, List.mem_flatMap]
      refine ⟨d, hd_mem, ?_⟩
      simp only [hnot0, ↓reduceIte, hnotdiv]
      exact hih

private lemma wu_all_in_initial :
    (List.range' 2 8).all (fun b =>
      (wuBacktrack b b 0 (List.range b)).all (fun m =>
        decide (306600196 < m) || wuInitial.contains m)) = true := by
  decide

private lemma isWuNumber_imp_mem_wuInitial {m : ℕ} (hm : m ≤ 306600196) (hw : isWuNumber m) :
    m ∈ wuInitial := by
  rcases hw with ⟨b, ds, hwd, heq⟩
  have hb9 : b ≤ 9 := base_le_nine hm hwd heq
  rcases hwd with ⟨hb2, hperm, hhead, hdiv⟩
  have hlen : ds.length = b := by simpa [List.length_range] using hperm.length_eq
  have htake : ds.take b = ds := List.take_of_length_le (by omega)
  have hmem : m ∈ wuBacktrack b b 0 (List.range b) := by
    rw [heq, wuPrefixValue, htake]
    simpa using wuBacktrack_complete b b [] ds (List.range b) 0
      (by simpa using hlen) hlen (by simp) hperm
      (fun _ => hhead) (fun j hj1 hj2 => hdiv j hj1 hj2)
  have hb_mem : b ∈ List.range' 2 8 := by
    rw [List.mem_range']
    exact ⟨b - 2, by omega, by omega⟩
  have hall := List.all_eq_true.mp (List.all_eq_true.mp wu_all_in_initial b hb_mem) m hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hall
  rcases hall with hgt | hin
  · omega
  · exact hin

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  exact ⟨isWuNumber_imp_mem_wuInitial hm, mem_wuInitial_imp_isWuNumber⟩
