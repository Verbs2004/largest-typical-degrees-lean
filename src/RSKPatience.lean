import RSKStandard

/-!
# Patience-sorting proof of Schensted's first-row theorem

Positions are natural numbers, so a chain can be built by ordinary list append.
Every annotated first-row entry carries a chain of the required length.  A
parallel level history proves that levels strictly increase along every
increasing subsequence.
-/

namespace LargestTypicalDegrees.RSK

open LargestTypicalDegrees.SideLength

/-- A chain ending in `v`, with `d + 1` entries, all before time `t`. -/
structure ChainValid (w : ℕ → ℕ) (t d v : ℕ) (c : List ℕ) : Prop where
  length : c.length = d + 1
  positions : c.Pairwise (· < ·)
  values : (c.map w).Pairwise (· < ·)
  last : (c.map w).getLast? = some v
  valueBound : ∀ z ∈ c.map w, z ≤ v
  timeBound : ∀ p ∈ c, p < t

/-- Entries at successive positions carry chains of successive lengths. -/
def AValid (w : ℕ → ℕ) (t d : ℕ) : List (ℕ × List ℕ) → Prop
  | [] => True
  | (v, c) :: rest => ChainValid w t d v c ∧ AValid w t (d + 1) rest

theorem ChainValid.weaken_time {w : ℕ → ℕ} {t t' d v : ℕ} {c : List ℕ}
    (h : ChainValid w t d v c) (ht : t ≤ t') : ChainValid w t' d v c where
  length := h.length
  positions := h.positions
  values := h.values
  last := h.last
  valueBound := h.valueBound
  timeBound := fun p hp => (h.timeBound p hp).trans_le ht

theorem AValid.weaken_time {w : ℕ → ℕ} {t t' d : ℕ} {row : List (ℕ × List ℕ)}
    (h : AValid w t d row) (ht : t ≤ t') : AValid w t' d row := by
  induction row generalizing d with
  | nil => trivial
  | cons a rest ih =>
      rcases a with ⟨v, c⟩
      exact ⟨h.1.weaken_time ht, ih h.2⟩

theorem chainValid_singleton (w : ℕ → ℕ) (t : ℕ) :
    ChainValid w (t + 1) 0 (w t) [t] where
  length := rfl
  positions := by simp
  values := by simp
  last := by simp
  valueBound := by simp
  timeBound := by simp

theorem chainValid_append {w : ℕ → ℕ} {t d a x : ℕ} {c : List ℕ}
    (hc : ChainValid w t d a c) (hax : a < x) (hx : w t = x) :
    ChainValid w (t + 1) (d + 1) x (c ++ [t]) where
  length := by simp [hc.length]
  positions := by
    rw [List.pairwise_append]
    refine ⟨hc.positions, by simp, ?_⟩
    intro p hp q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact hc.timeBound p hp
  values := by
    rw [List.map_append, List.pairwise_append]
    refine ⟨hc.values, by simp, ?_⟩
    intro p hp q hq
    simp only [List.map_singleton, List.mem_singleton] at hq
    subst q
    exact (hc.valueBound p hp).trans_lt (by simpa [hx] using hax)
  last := by simp [hx]
  valueBound := by
    intro z hz
    rw [List.map_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact (hc.valueBound z hz).trans (hax.le)
    · simp only [List.map_singleton, List.mem_singleton] at hz
      subst z
      exact hx.le
  timeBound := by
    intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact (hc.timeBound p hp).trans (Nat.lt_succ_self t)
    · simp only [List.mem_singleton] at hp
      subst p
      exact Nat.lt_succ_self t

/-- Annotated row bumping.  The candidate chain is rebuilt whenever the new
value passes an entry, using that entry's chain followed by the new position. -/
def abump (pos x : ℕ) (cand : List ℕ) : List (ℕ × List ℕ) →
    List (ℕ × List ℕ) × Option ℕ
  | [] => ([(x, cand)], none)
  | (a, c) :: rest =>
      if x < a then ((x, cand) :: rest, some a)
      else
        let p := abump pos x (c ++ [pos]) rest
        ((a, c) :: p.1, p.2)

/-- Annotated bumping has exactly the same values as ordinary bumping. -/
theorem abump_values (pos x : ℕ) (cand : List ℕ) (row : List (ℕ × List ℕ)) :
    ((abump pos x cand row).1.map Prod.fst, (abump pos x cand row).2) =
      bump x (row.map Prod.fst) := by
  induction row generalizing cand with
  | nil => rfl
  | cons a rest ih =>
      rcases a with ⟨v, c⟩
      by_cases hxv : x < v
      · simp [abump, bump, hxv]
      · simp only [abump, bump, hxv, if_false, List.map_cons]
        have h := ih (c ++ [pos])
        exact congrArg (fun p => (v :: p.1, p.2)) h

/-- Annotated bumping preserves all chain witnesses. -/
theorem abump_valid {w : ℕ → ℕ} {t d x : ℕ} {cand : List ℕ}
    {row : List (ℕ × List ℕ)} (hcand : ChainValid w (t + 1) d x cand)
    (hrow : AValid w t d row) (hx : x ∉ row.map Prod.fst) (hxw : w t = x) :
    AValid w (t + 1) d (abump t x cand row).1 := by
  induction row generalizing d cand with
  | nil => exact ⟨hcand, trivial⟩
  | cons a rest ih =>
      rcases a with ⟨v, c⟩
      rcases hrow with ⟨hv, hrest⟩
      by_cases hxv : x < v
      · simp only [abump, hxv, if_true]
        exact ⟨hcand, hrest.weaken_time (Nat.le_succ t)⟩
      · have hvx : v < x := by
          have hne : v ≠ x := by
            intro h
            subst v
            exact hx (by simp)
          omega
        have hc : ChainValid w (t + 1) (d + 1) x (c ++ [t]) :=
          chainValid_append hv hvx hxw
        simp only [abump, hxv, if_false]
        refine ⟨hv.weaken_time (Nat.le_succ t), ?_⟩
        exact ih hc hrest (by
          intro hmem
          exact hx (by simp [hmem]))

/-- Position at which a value is inserted into a row. -/
def place (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => if x < a then 0 else place x rest + 1

theorem length_le_bump (x : ℕ) (row : List ℕ) : row.length ≤ (bump x row).1.length := by
  cases hb : bump x row with
  | mk new opt =>
      cases opt with
      | none => rw [length_bump_none hb]; omega
      | some y => rw [length_bump_some hb]

/-- Existing entries can only move down under bumping. -/
theorem getElem_bump_le {x : ℕ} {row new : List ℕ} {o : Option ℕ}
    (hb : bump x row = (new, o)) {j : ℕ} (hj : j < row.length)
    (hjn : j < new.length) : new[j] ≤ row[j] := by
  induction row generalizing x new o j with
  | nil => simp at hj
  | cons a rest ih =>
      by_cases hxa : x < a
      · rw [bump_cons_of_lt rest hxa] at hb
        cases hb
        cases j with
        | zero => exact hxa.le
        | succ j => exact le_rfl
      · cases htail : bump x rest with
        | mk newTail opt =>
            rw [bump_cons_of_not_lt rest hxa, htail] at hb
            cases hb
            cases j with
            | zero => exact le_rfl
            | succ j =>
                exact ih htail (by simpa using hj) (by simpa using hjn)

@[simp] theorem place_le_length (x : ℕ) (row : List ℕ) : place x row ≤ row.length := by
  induction row generalizing x with
  | nil => simp [place]
  | cons a rest ih =>
      by_cases hxa : x < a <;> simp [place, hxa]
      have := ih x
      omega

theorem getElem_place {x : ℕ} {row : List ℕ} :
    ∃ h : place x row < (bump x row).1.length, (bump x row).1[place x row] = x := by
  induction row generalizing x with
  | nil => simp [bump, place]
  | cons a rest ih =>
      by_cases hxa : x < a
      · simp [bump_cons_of_lt rest hxa, place, hxa]
      · have hl : place x rest < (bump x rest).1.length := (ih (x := x)).1
        have heq : (bump x rest).1[place x rest] = x := (ih (x := x)).2
        rw [bump_cons_of_not_lt rest hxa]
        simp only [place, hxa, if_false, List.length_cons]
        refine ⟨by omega, ?_⟩
        exact heq

/-- If the entry at position `p` is already smaller than `x`, sortedness forces
insertion strictly to the right of `p`. -/
theorem place_gt_of_getElem_lt {x : ℕ} {row : List ℕ} (hs : row.SortedLT)
    {p : ℕ} (hp : p < row.length) (hx : row[p] < x) : p < place x row := by
  induction p generalizing row with
  | zero =>
      cases row with
      | nil => simp at hp
      | cons a rest =>
          have ha : ¬ x < a := not_lt_of_ge (by simpa using hx.le)
          rw [place, if_neg ha]
          exact Nat.zero_lt_succ _
  | succ p ih =>
      cases row with
      | nil => simp at hp
      | cons a rest =>
          have hs' := List.sortedLT_iff_pairwise.mp hs
          have hrel : a < (a :: rest)[p + 1]'hp :=
            List.pairwise_iff_getElem.mp hs' 0 (p + 1) (by simp) hp (by omega)
          have ha : a < x := hrel.trans hx
          have htail := ih (row := rest) (List.sortedLT_iff_pairwise.mpr hs'.tail)
            (by simpa using hp) (by simpa using hx)
          rw [place, if_neg (by omega)]
          omega


/-- The online patience state: annotated row and the level assigned at every
past time. -/
structure AState where
  time : ℕ
  row : List (ℕ × List ℕ)
  levels : List ℕ

def values (s : AState) : List ℕ := s.row.map Prod.fst

def level (s : AState) (u : ℕ) : ℕ := s.levels.getD u 0

def astep (x : ℕ) (s : AState) : AState where
  time := s.time + 1
  row := (abump s.time x [s.time] s.row).1
  levels := s.levels ++ [place x (values s)]

def emptyAState : AState := ⟨0, [], []⟩

def arunTimes (w : ℕ → ℕ) (ts : List ℕ) : AState :=
  List.foldl (fun s t => astep (w t) s) emptyAState ts

theorem arunTimes_concat (w : ℕ → ℕ) (ts : List ℕ) (t : ℕ) :
    arunTimes w (ts ++ [t]) = astep (w t) (arunTimes w ts) := by
  simp [arunTimes, List.foldl_concat]

@[simp] theorem time_arunTimes (w : ℕ → ℕ) (ts : List ℕ) :
    (arunTimes w ts).time = ts.length := by
  induction ts using List.reverseRecOn with
  | nil => rfl
  | append_singleton ts t ih => simp [arunTimes_concat, astep, ih]

@[simp] theorem levels_length_arunTimes (w : ℕ → ℕ) (ts : List ℕ) :
    (arunTimes w ts).levels.length = ts.length := by
  induction ts using List.reverseRecOn with
  | nil => rfl
  | append_singleton ts t ih => simp [arunTimes_concat, astep, ih]

theorem values_astep (x : ℕ) (s : AState) :
    values (astep x s) = (bump x (values s)).1 := by
  have h := abump_values s.time x [s.time] s.row
  exact congrArg Prod.fst h

theorem level_astep_of_lt {x : ℕ} {s : AState} {u : ℕ} (hu : u < s.levels.length) :
    level (astep x s) u = level s u := by
  exact List.getD_append s.levels [place x (values s)] 0 u hu

/-- All online invariants used in both directions of the LIS proof. -/
structure PValid (w : ℕ → ℕ) (s : AState) : Prop where
  chains : AValid w s.time 0 s.row
  sorted : (values s).SortedLT
  levelsLength : s.levels.length = s.time
  levelBound : ∀ u < s.time, level s u < (values s).length ∧
    (values s).getD (level s u) 0 ≤ w u
  valuesBound : ∀ v ∈ values s, ∃ u < s.time, v = w u

theorem pvalid_empty (w : ℕ → ℕ) : PValid w emptyAState where
  chains := trivial
  sorted := by simp [values, emptyAState, List.sortedLT_iff_pairwise]
  levelsLength := rfl
  levelBound := by simp [emptyAState]
  valuesBound := by simp [values, emptyAState]

theorem pvalid_step {w : ℕ → ℕ} {x : ℕ} {s : AState}
    (hv : PValid w s) (hx : x ∉ values s) (hxw : w s.time = x) :
    PValid w (astep x s) := by
  have hvalues : values (astep x s) = (bump x (values s)).1 := values_astep x s
  have hcand : ChainValid w (s.time + 1) 0 x [s.time] := by
    simpa [hxw] using chainValid_singleton w s.time
  have hlen : (values s).length ≤ (values (astep x s)).length := by
    rw [hvalues]
    exact length_le_bump x (values s)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact abump_valid hcand hv.chains hx hxw
  · rw [hvalues]
    exact sorted_bump hv.sorted hx
  · simp [astep, hv.levelsLength]
  · intro u hu
    by_cases hu' : u < s.time
    · have hlevel : level (astep x s) u = level s u := by
        apply level_astep_of_lt
        rwa [hv.levelsLength]
      have hold := hv.levelBound u hu'
      have hpnew : level (astep x s) u < (values (astep x s)).length := by
        rw [hlevel]
        exact hold.1.trans_le hlen
      refine ⟨hpnew, ?_⟩
      have hpnew' : level s u < (values (astep x s)).length := by
        rwa [← hlevel]
      have hjn : level s u < (bump x (values s)).1.length := by
        rwa [← hvalues]
      have hb := getElem_bump_le (x := x) (row := values s) (o := (bump x (values s)).2)
        rfl (j := level s u) hold.1 hjn
      have holdD : (values s).getD (level s u) 0 = (values s)[level s u] :=
        List.getD_eq_getElem _ _ hold.1
      rw [hlevel, List.getD_eq_getElem _ _ hpnew']
      rw [List.getElem_of_eq hvalues hpnew']
      have hold' : (values s)[level s u] ≤ w u := by
        rw [← holdD]
        exact hold.2
      exact hb.trans hold' 
    · have hu0 : u = s.time := by
        change u < s.time + 1 at hu
        omega
      subst u
      have hlevel : level (astep x s) s.time = place x (values s) := by
        rw [level, astep]
        simp only
        rw [List.getD_append_right _ _ _ _ (by simpa [hv.levelsLength])]
        simp [hv.levelsLength]
      have hp := getElem_place (x := x) (row := values s)
      have hpnew : level (astep x s) s.time < (values (astep x s)).length := by
        rw [hlevel, hvalues]
        exact hp.1
      refine ⟨hpnew, ?_⟩
      have hp' : place x (values s) < (values (astep x s)).length := by
        rwa [← hlevel]
      rw [hlevel, List.getD_eq_getElem _ _ hp']
      rw [List.getElem_of_eq hvalues hp']
      exact (hp.2.trans hxw.symm).le
  · intro v hv'
    rw [hvalues] at hv'
    rcases mem_old_or_bumped_of_mem_bump hv' with rfl | hv'
    · exact ⟨s.time, Nat.lt_succ_self _, hxw.symm⟩
    · rcases hv.valuesBound v hv' with ⟨u, hu, heq⟩
      exact ⟨u, hu.trans (Nat.lt_succ_self _), heq⟩

theorem pvalid_arun_range (w : ℕ → ℕ) (n : ℕ)
    (hinj : Set.InjOn w (Set.Iio n)) : PValid w (arunTimes w (List.range n)) := by
  induction n with
  | zero => simpa [arunTimes] using pvalid_empty w
  | succ n ih =>
      have hinj' : Set.InjOn w (Set.Iio n) := by
        intro a ha b hb heq
        apply hinj (by simpa using ha.trans (Nat.lt_succ_self n))
          (by simpa using hb.trans (Nat.lt_succ_self n)) heq
      have hv := ih hinj'
      rw [List.range_succ, arunTimes_concat]
      apply pvalid_step hv
      · have htime : (arunTimes w (List.range n)).time = n := by simp
        intro hx
        rcases hv.valuesBound (w n) hx with ⟨u, hu, heq⟩
        rw [htime] at hu
        have huv : n = u := by
          apply hinj (by simp) (by simp; omega)
          exact heq
        omega
      · simp

/-- The first row of actual RSK insertion. -/
def firstRow (rows : List (List ℕ)) : List ℕ := rows.head?.getD []

theorem firstRow_insert (x : ℕ) (rows : List (List ℕ)) :
    firstRow (insert x rows).1 = (bump x (firstRow rows)).1 := by
  cases rows with
  | nil => rfl
  | cons row rows =>
      cases hb : bump x row with
      | mk new opt =>
          cases opt with
          | none => simp [firstRow, insert_cons_none hb, hb]
          | some y => simp [firstRow, insert_cons_some hb, hb]

/-- Annotated patience values are exactly the actual RSK first row. -/
theorem values_arunTimes (w : ℕ → ℕ) (ts : List ℕ) :
    values (arunTimes w ts) = firstRow (run (ts.map w)).p := by
  induction ts using List.reverseRecOn with
  | nil => rfl
  | append_singleton ts t ih =>
      rw [arunTimes_concat, values_astep, List.map_append, List.map_singleton, run_concat]
      change (bump (w t) (values (arunTimes w ts))).1 =
        firstRow (insert (w t) (run (ts.map w)).p).1
      rw [firstRow_insert, ih]

/-- Read the chain carried by an annotated entry. -/
theorem AValid.get {w : ℕ → ℕ} {t d : ℕ} {row : List (ℕ × List ℕ)}
    (h : AValid w t d row) {j : ℕ} (hj : j < row.length) :
    ChainValid w t (d + j) row[j].1 row[j].2 := by
  induction row generalizing d j with
  | nil => simp at hj
  | cons a rest ih =>
      rcases a with ⟨v, c⟩
      cases j with
      | zero => simpa using h.1
      | succ j =>
          have hj' : j < rest.length := by simpa using hj
          change ChainValid w t (d + (j + 1)) (rest[j]'hj').1 (rest[j]'hj').2
          rw [show d + (j + 1) = (d + 1) + j by omega]
          exact ih h.2 hj' 


/-- The permutation regarded as a function on all natural positions. -/
def wordFun {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) : ℕ :=
  if h : t < n then (σ ⟨t, h⟩ : ℕ) else 0

@[simp] theorem wordFun_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {t : ℕ} (h : t < n) :
    wordFun σ t = (σ ⟨t, h⟩ : ℕ) := by simp [wordFun, h]

theorem injOn_wordFun {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Set.InjOn (wordFun σ) (Set.Iio n) := by
  intro a ha b hb hab
  have ha' : a < n := ha
  have hb' : b < n := hb
  simp only [wordFun_of_lt σ ha', wordFun_of_lt σ hb'] at hab
  have heq : (⟨a, ha'⟩ : Fin n) = ⟨b, hb'⟩ := by
    apply σ.injective
    exact Fin.ext hab
  exact congrArg Fin.val heq

/-- Convert a stored natural-position chain to the accepted LIS predicate. -/
theorem chainValid_hasIncreasing {n : ℕ} (σ : Equiv.Perm (Fin n))
    {t d v : ℕ} {c : List ℕ} (htn : t ≤ n)
    (h : ChainValid (wordFun σ) t d v c) : HasIncreasingSubsequence σ (d + 1) := by
  let ix : Fin (d + 1) → Fin c.length := fun i => Fin.cast h.length.symm i
  let f : Fin (d + 1) → Fin n := fun i =>
    ⟨c.get (ix i), (h.timeBound _ (List.get_mem _ _)).trans_le htn⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_get.mp h.positions (ix i) (ix j) hij
  · intro i j hij
    have hr := List.pairwise_iff_getElem.mp h.values (ix i).1 (ix j).1
      (by simpa using (ix i).2) (by simpa using (ix j).2) hij
    have hi := (h.timeBound (c.get (ix i)) (List.get_mem _ _)).trans_le htn
    have hj := (h.timeBound (c.get (ix j)) (List.get_mem _ _)).trans_le htn
    change (σ (f i) : ℕ) < (σ (f j) : ℕ)
    simp only [List.getElem_map, ← List.get_eq_getElem] at hr
    rw [wordFun_of_lt σ hi, wordFun_of_lt σ hj] at hr
    simpa [f] using hr

/-- Every length up to the final patience-row length is realized. -/
theorem hasIncreasing_of_le_values {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (hk : k ≤ (values (arunTimes (wordFun σ) (List.range n))).length) :
    HasIncreasingSubsequence σ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨fun i => Fin.elim0 i, by intro i; exact Fin.elim0 i,
      by intro i; exact Fin.elim0 i⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hv := pvalid_arun_range (wordFun σ) n (injOn_wordFun σ)
  have hj : k - 1 < (arunTimes (wordFun σ) (List.range n)).row.length := by
    simpa [values] using (show k - 1 < (values (arunTimes (wordFun σ)
      (List.range n))).length by omega)
  have hc := AValid.get hv.chains hj
  have hc' : ChainValid (wordFun σ) n (0 + (k - 1))
      (arunTimes (wordFun σ) (List.range n)).row[k - 1].1
      (arunTimes (wordFun σ) (List.range n)).row[k - 1].2 := by
    simpa using hc
  have hi := chainValid_hasIncreasing σ (t := n) (d := 0 + (k - 1)) le_rfl hc'
  simpa [Nat.zero_add, Nat.sub_add_cancel hkpos] using hi

/-- Level assigned at time `u`, read immediately after that insertion. -/
def levelAt (w : ℕ → ℕ) (u : ℕ) : ℕ :=
  level (arunTimes w (List.range (u + 1))) u

theorem levelAt_current (w : ℕ → ℕ) (u : ℕ) :
    levelAt w u = place (w u) (values (arunTimes w (List.range u))) := by
  rw [levelAt, List.range_succ, arunTimes_concat, level, astep]
  simp only
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- Later insertions do not change an old level. -/
theorem levelAt_stable (w : ℕ → ℕ) {u v : ℕ} (hu : u < v) :
    levelAt w u = level (arunTimes w (List.range v)) u := by
  induction v with
  | zero => omega
  | succ v ih =>
      by_cases huv : u < v
      · rw [List.range_succ, arunTimes_concat,
          level_astep_of_lt (by simp; omega)]
        exact ih huv
      · have h : u = v := by omega
        subst u
        rfl

theorem levelAt_lt_final_length (w : ℕ → ℕ) {n u : ℕ}
    (hinj : Set.InjOn w (Set.Iio n)) (hu : u < n) :
    levelAt w u < (values (arunTimes w (List.range n))).length := by
  have hv := pvalid_arun_range w n hinj
  have hb := hv.levelBound u (by simpa using hu)
  rw [levelAt_stable w hu]
  exact hb.1

theorem levelAt_lt_of_lt {w : ℕ → ℕ} {n u v : ℕ}
    (hinj : Set.InjOn w (Set.Iio n)) (hvn : v ≤ n) (huv : u < v)
    (hw : w u < w v) : levelAt w u < levelAt w v := by
  have hinj' : Set.InjOn w (Set.Iio v) := by
    intro a ha b hb heq
    exact hinj (lt_of_lt_of_le ha hvn) (lt_of_lt_of_le hb hvn) heq
  have hv := pvalid_arun_range w v hinj'
  have hb := hv.levelBound u (by simpa using huv)
  have hget : (values (arunTimes w (List.range v))).getD
      (level (arunTimes w (List.range v)) u) 0 ≤ w u := hb.2
  have hlt : (values (arunTimes w (List.range v)))[
      level (arunTimes w (List.range v)) u]'hb.1 < w v := by
    rw [List.getD_eq_getElem _ _ hb.1] at hget
    exact hget.trans_lt hw
  have hp := place_gt_of_getElem_lt hv.sorted hb.1 hlt
  calc
    levelAt w u = level (arunTimes w (List.range v)) u := levelAt_stable w huv
    _ < place (w v) (values (arunTimes w (List.range v))) := hp
    _ = levelAt w v := (levelAt_current w v).symm

/-- Conversely, an increasing `k`-subsequence forces at least `k` levels. -/
theorem le_values_of_hasIncreasing {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (h : HasIncreasingSubsequence σ k) :
    k ≤ (values (arunTimes (wordFun σ) (List.range n))).length := by
  rcases h with ⟨f, hf, hv⟩
  let L := (values (arunTimes (wordFun σ) (List.range n))).length
  let g : Fin k → Fin L := fun i =>
    ⟨levelAt (wordFun σ) (f i : ℕ),
      levelAt_lt_final_length (wordFun σ) (injOn_wordFun σ) (f i).2⟩
  have hg : StrictMono g := by
    intro i j hij
    apply levelAt_lt_of_lt (injOn_wordFun σ) (f j).2.le (hf hij)
    have hv' := hv hij
    change (σ (f i) : ℕ) < (σ (f j) : ℕ) at hv'
    simpa [wordFun, (f i).2, (f j).2] using hv'
  have hc := Fintype.card_le_of_injective g hg.injective
  simpa [L] using hc

/-- Schensted's first-row theorem for the actual insertion algorithm. -/
theorem firstRow_length_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    k ≤ (firstRow (run ((List.range n).map (wordFun σ))).p).length ↔
      HasIncreasingSubsequence σ k := by
  rw [← values_arunTimes (wordFun σ) (List.range n)]
  exact ⟨hasIncreasing_of_le_values σ, le_values_of_hasIncreasing σ⟩

end LargestTypicalDegrees.RSK
