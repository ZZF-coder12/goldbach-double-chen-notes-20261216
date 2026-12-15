"""Generate an isolated Apache-licensed refinement of the two-dimensional sieve."""
from pathlib import Path
import re, json, sys
check_only='--check' in sys.argv[1:]
here=Path(__file__).resolve().parent
src=here.parents[1]/'lean'
old=(src/'DoubleChenBetaCore.lean').read_text(encoding='utf8').splitlines()
cert=json.loads((here/'small.json').read_text())
def get(m,n):
    return '\n'.join(old[m-1:n])+'\n'
def adapt(s):
    s=s.replace('5500','55000').replace('5501','55001')
    s=s.replace('9 / 1000','9 / 10000').replace('991 / 1000','9991 / 10000')
    s=re.sub(r'\b101 / 100\b','1001 / 1000',s)
    s=re.sub(r'\b1 / 100\b','1 / 1000',s)
    s=s.replace('11 / 2','5').replace('11/2','5').replace('9 / 2','4')
    return s
header="""/- Adapted under Apache-2.0 from wenan4,
   https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   and Goldbach-Proofs Conjectures/Cuts/Task53315ea94d81272b7a2b7e5e.lean.
   This variant uses beta 5, a finer Euler bound and new step certificates. -/
"""
def emit(mod,deps,body):
    s=header+'\n'.join('import '+x for x in deps)+'\n\nopen scoped BigOperators\nnamespace DoubleChen.PrimeSieve.Fine\n\n'+body+'\nend DoubleChen.PrimeSieve.Fine\n'
    f=src/(mod+'.lean')
    if check_only:
        if not f.exists() or f.read_text(encoding='utf8')!=s:
            raise RuntimeError('module mismatch: '+mod)
        print(mod,'matches')
    elif not f.exists() or f.read_text(encoding='utf8')!=s:
        f.write_text(s,encoding='utf8',newline='\n')
body=adapt(get(12,19)+get(615,1780)+get(2492,2628))
body=body.replace('private noncomputable def phiTail','noncomputable def phiTail')
for x in ('op_step_le','op_expTail_le','Vbig_sub_Gbig_false','Gbig_sub_Vbig_true'):
    body=body.replace('private lemma '+x,'lemma '+x)
emit('FineBetaBasis',['DoubleChenBetaCore'],body)
def numerals(l):
    chunks=[', '.join(map(str,l[i:i+16])) for i in range(0,len(l),16)]
    return '[ '+',\n    '.join(chunks)+' ]'
def ints(s):
    return re.sub(r'\b(36|44|72)\b',lambda x:str({'36':128,'44':160,'72':288}[x[0]]),s)
num="""/-!
The step values are in units of 1/10000. Only integer arithmetic is used
in the checks. Evaluation at a grid point with numerator s16 uses
the common denominator 10^9 * s16^2, with the argument s16 / 64.
-/
set_option maxRecDepth 4096
def certSA : List ℕ :=\n  """+numerals(cert['S_A'])+'\n\ndef certSB : List ℕ :=\n  '+numerals(cert['S_B'])+'\n\n'
num+=ints(get(1791,1798)).replace('(160, 62)','(160, '+str(cert['stepsB'][0][1])+')')
def neval(s):
    return (s.replace('3154432',str(1001*122*64**2))
        .replace('124 * (','1984 * (').replace('404 *','4004 *')
        .replace('100 * s16','1000 * s16').replace('10 * p.2','100 * p.2')
        .replace(' + 8)',' + 32)').replace('12300','1968000')
        .replace('1000 * sval','100000 * sval').replace('144 + k','4 * (144 + k)'))
num+=neval(get(1812,1820)+get(1822,1827)+get(1832,1838)).replace('private def','def')
num+=ints(get(1839,1857)).replace('private lemma','lemma').replace('988','9981')
num+='\nlemma upper_trunc : ((stepsA.filter fun p => 192 ≤ p.1).map Prod.snd).sum = 2824 := by decide\n'
num+='lemma lower_trunc : ((stepsB.filter fun p => 192 ≤ p.1).map Prod.snd).sum = 2738 := by decide\n'
emit('FineBetaNumbers',['Mathlib.Data.Nat.Basic','Mathlib.Algebra.BigOperators.Group.Finset.Basic'],num)
def step(s):
    s=s.replace('(q.2 : ℝ) / 1000','(q.2 : ℝ) / 10000')
    s=s.replace('(p.2 : ℝ) / 1000','(p.2 : ℝ) / 10000')
    s=s.replace(' / 8',' / 32')
    s=s.replace('11 / 2','5').replace('9 / 2','4')
    s=s.replace('101 / 100 :','1001 / 1000 :').replace('(1 / 100 :','(1 / 1000 :')
    s=re.sub(r'\b100 \* (?=\(\(1 / 1000|\(∑|expTail|Real.exp|\(123 /|\(124 /)','16 * ',s)
    return s
def vals(s):
    s=step(s)
    s=neval(s)
    s=s.replace('(s16 : ℝ) / 16','(s16 : ℝ) / 64')
    s=s.replace('s16 < 160','s16 < 640').replace('(s16 : ℝ) ≤ 160','(s16 : ℝ) ≤ 640')
    s=s.replace('100 * (s16 : ℝ)','1000 * (s16 : ℝ)')
    s=s.replace('101 * 122 / (100 *','1001 * 122 / (1000 *')
    s=s.replace('10 * q.2 *','100 * q.2 *')
    s=s.replace('((1000000 : ℝ) * (s16','((1000000000 : ℝ) * (s16')
    s=s.replace('1000 * S.getD','100000 * S.getD')
    s=s.replace(' / 1000 : ℝ) + (S.getD',' / 1000 : ℝ) + (S.getD')
    s=s.replace('S.getD i 0 : ℝ) / 1000','S.getD i 0 : ℝ) / 10000')
    s=s.replace('p => base8 + i + 1 ≤ p.1).map Prod.snd).sum : ℕ) / 1000','p => base8 + i + 1 ≤ p.1).map Prod.snd).sum : ℕ) / 10000')
    s=s.replace('8 * s - (base8','32 * s - (base8')
    return s
major=step(get(1858,1860))
op=step(get(1913,1974))
ev=vals(get(1975,2098)).replace("field_simp [hs16R.ne']\n  -- Step 2","field_simp [hs16R.ne']\n          ring\n  -- Step 2")
math=major+'\n'+get(1878,1912)+'\n'+op+'\n'+ev
emit('FineBetaOps',['FineBetaBasis','FineBetaNumbers'],math.replace('private lemma','lemma'))
bounds=ints(vals(get(2100,2324)))
bounds=bounds.replace('s16 < 160','s16 < 640').replace('sum : ℕ) / (1000 : ℝ)','sum : ℕ) / (10000 : ℝ)')
late=ints(step(get(2325,2449))).replace('988','9981').replace('(9981 : ℝ) / 1000','(9981 : ℝ) / 10000')
late=late.replace('sum : ℕ) / (1000 : ℝ)','sum : ℕ) / (10000 : ℝ)')

conclusion="""
private lemma final_majorant {s : ℝ} (hs : (191/32 : ℝ) < s)
    (steps : List (ℕ × ℕ)) (v : ℕ)
    (h : ((steps.filter fun p => 192 ≤ p.1).map Prod.snd).sum = v) :
    majorFun steps s ≤ 16 * (124/1000000 : ℝ) + (v:ℝ) / 10000 := by
  have hsum (l : List (ℕ × ℕ)) :
      (l.map fun p => if s ≤ (p.1:ℝ)/32 then (p.2:ℝ)/10000 else 0).sum ≤
        (((l.filter fun p => 192 ≤ p.1).map Prod.snd).sum : ℕ) / (10000:ℝ) := by
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons]
      split_ifs with hsle hc
      · simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
        exact add_le_add le_rfl ih
      · exfalso
        have hp : p.1 ≤ 191 := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hc)
          omega
        have hr : (p.1 : ℝ) ≤ 191 := by exact_mod_cast hp
        linarith
      · simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
        exact add_le_add (by positivity) ih
      · simpa only [zero_add] using ih
  have he : Real.exp (-max s 9) ≤ 124 / 1000000 :=
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_right s 9))).trans exp_neg_nine_bounds.2
  have hv := hsum steps
  rw [h] at hv
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hv

/-- Upper and lower sieve comparisons at the same cutoff. -/
lemma Gbig_upper {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D)
    (hs : (191/32 : ℝ) < Real.log D / Real.log (y : ℝ)) :
    Gbig n true D y ≤ (1284384/1000000:ℝ) * Vbig n y := by
  have h := (sieve_main_bound y n D hy hD).1 (by linarith)
  have he := mul_le_mul_of_nonneg_right (final_majorant hs stepsA 2824 upper_trunc)
    (Vbig_pos n y).le
  linarith only [h,he]

lemma Gbig_lower {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D)
    (hs : (191/32 : ℝ) < Real.log D / Real.log (y : ℝ)) :
    (724216/1000000:ℝ) * Vbig n y ≤ Gbig n false D y := by
  have h := (sieve_main_bound y n D hy hD).2
  have he := mul_le_mul_of_nonneg_right (final_majorant hs stepsB 2738 lower_trunc)
    (Vbig_pos n y).le
  linarith only [h,he]

#print axioms Gbig_upper
#print axioms Gbig_lower
"""
emit('FineBeta',['FineBetaOps'],'set_option maxRecDepth 4096\n'+bounds+'\n'+late+conclusion)
ss=(src/'DoubleChenBetaScale.lean').read_text(encoding='utf8')
scale='open Filter\nopen scoped Topology\n\n'+ss[ss.index('noncomputable def bigLevel'):ss.index('theorem below_cut_iff')]
scale+=ss[ss.index('private noncomputable def levelConstant'):ss.index('end DoubleChen.PrimeSieve')]
scale=scale.replace('5.9 leaves','5.99 leaves')
scale=scale.replace('59/10','599/100').replace('119/120','1199/1200').replace('61/120','601/1200').replace('59/120','599/1200')
scale=re.sub(r'\b1/120\b','1/1200',scale)
scale=scale.replace('(599/100:ℝ) ≤ Real.log','(191/32:ℝ) < Real.log').replace("(Real.log_pos hyr).ne']","(Real.log_pos hyr).ne']; norm_num")
plain=scale[scale.index('theorem usable_scale'):scale.index(':= by\n  have hB :')]+':=\n  usable_scale_pow P 4 hC he\n'
scale=scale.replace('theorem usable_scale (P : ℕ)','theorem usable_scale_pow (P k : ℕ)')
scale=scale.replace('(Real.log N)^4','(Real.log N)^k').replace('(6:ℝ)','((k+2:ℕ):ℝ)')
scale=scale.replace('Real.rpow_ofNat','Real.rpow_natCast').replace('Real.log N^6','Real.log N^(k+2)')
scale=scale.replace('rw [←hpowEq]','rw [←hpowEq,pow_add]')
emit('FineBetaScale',['DoubleChenBetaScale'],scale+plain)
def rows(file,m,n):
    return '\n'.join((src/file).read_text(encoding='utf8').splitlines()[m-1:n])+'\n'
def down(m,n): return rows(here/'DoubleChenBetaWeights.source',m,n)
def up(m,n): return rows('BoundUpper.lean',m,n)
lower=down(6,8)+down(12,87)+down(92,176)
lower=lower.replace('(59/10:ℝ)≤Real.log D','(191/32:ℝ)<Real.log D')
lower=lower.replace('mainMass N*(Vsmall N*Vbig N y/3)','mainMass N*(Vsmall N*Vbig N y*(724216/1000000))')
lower=lower.replace('Gbig_lower_third','Gbig_lower')
upper='\nopen scoped Classical\n\n'+up(14,14)+up(43,122)
for x in ('pairs','parts','point','coefficient_mass'):
    upper=re.sub(r'\b'+x+r'\b','up_'+x,upper)
upper+="""
private noncomputable def upRow {α : Type*} (A : Finset α)
    (w : α → ℝ) (g : α → ℕ) (d : ℕ) :=
  ∑ x ∈ A.filter (fun x => d ∣ g x), w x

private theorem weighted_upper {α : Type*} (A : Finset α) (w : α → ℝ)
    (g : α → ℕ) (hw : ∀ x ∈ A, 0 ≤ w x) {y : ℕ} (D : ℝ) (hy : w0Const ≤ y) :
    (∑ x ∈ A.filter (fun x => sifted y (g x)), w x) ≤
      ∑ i ∈ up_pairs D y, coeff i * upRow A w g (divisor i) := by
  have eq : (∑ i ∈ up_pairs D y, coeff i * upRow A w g (divisor i)) =
      ∑ x ∈ A, (∑ i ∈ up_pairs D y, if divisor i ∣ g x then coeff i else 0) * w x := by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [upRow,sum_filter,mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp_all
  rw [eq,sum_filter]
  apply sum_le_sum
  intro x hx
  have h := mul_le_mul_of_nonneg_right (up_point (D:=D) hy (g x)) (hw x hx)
  simpa only [ite_mul, one_mul, zero_mul] using h

/-- Upper comparison for any nonnegative weighted sequence with the
two-shift local densities. The total order of the error is explicit. -/
theorem combined_upper {α : Type*} (A : Finset α) (w : α → ℝ) (g : α → ℕ)
    {N y Z : ℕ} {D M E : ℝ} (hw : ∀ x ∈ A, 0 ≤ w x) (hm : 0 ≤ M) (he : 0 ≤ E)
    (hy : w0Const ≤ y) (hD : 1 < D)
    (hratio : (191/32:ℝ) < Real.log D / Real.log y) (hZ : D ≤ Z)
    (hrow : ∀ d : ℕ, 0 < d → d ≤ P0Const*Z → Nat.Coprime 6 d → Squarefree d →
      (∀ q ∈ d.primeFactors, q < y) →
      |(∑ x ∈ A.filter (fun x => d ∣ g x), w x) - density N d*M| ≤
        2^d.primeFactors.card*E) :
    (∑ x ∈ A.filter (fun x => sifted y (g x)),w x) ≤
      M*(Vsmall N*Vbig N y*(1284384/1000000)) + smallCost*Z*(1+Real.log Z)^2*E := by
  let S := sieveSupp true D y
  have ds {d} (hd : d∈S) : d≤Z := by exact_mod_cast ((sieveSupp_lt_D y D).2 hD d hd).le.trans hZ
  have sumD := OAI.Problem337.SelbergError.sum_squarefree_pow_le S 2 Z
    (fun d hd => (sieveSupp_props y true D d hd).2.1)
    (fun d hd => mem_Icc.mpr ⟨(sieveSupp_props y true D d hd).1,ds hd⟩)
  have delta (i) (hi : i ∈ up_pairs D y) : coeff i * upRow A w g (divisor i) ≤
      coeff i * (density N (divisor i)*M) + (2:ℝ)^smallPrimes.card*((2:ℝ)^i.2.primeFactors.card*E) := by
    obtain ⟨s,d⟩ := i
    obtain ⟨hsp,hd⟩ := mem_product.mp hi
    have hs := mem_powerset.mp hsp
    obtain ⟨_,hsq,hfac,h6⟩ := up_parts hi
    have hmax := (prod_subset_smallPrimes_props hs).2.2.2
    have hdz : divisor (s,d) ≤ P0Const*Z := Nat.mul_le_mul hmax (ds hd)
    have hq : ∀ q ∈ (divisor (s,d)).primeFactors, q < y := by
      intro q hq
      rw [hfac] at hq
      rcases mem_union.mp hq with h | h
      · exact ((mem_Ico.mp (mem_filter.mp (hs h)).1).2.trans_le hy)
      · exact (sieveSupp_props y true D d hd).2.2 q h |>.2
    have hE := hrow _ (Nat.pos_of_ne_zero hsq.ne_zero) hdz h6 hsq hq
    have hcard := (hfac ▸ card_union_le s d.primeFactors :
      (divisor (s,d)).primeFactors.card ≤ s.card+d.primeFactors.card)
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (hcard.trans (Nat.add_le_add_right (card_le_card hs) _))
    have hsign : |coeff (s,d)|=1 := by simp [coeff,abs_pow]
    have habs : |coeff (s,d)*(upRow A w g (divisor (s,d))-density N (divisor (s,d))*M)| ≤ _ := calc
      _ = |upRow A w g (divisor (s,d))-density N (divisor (s,d))*M| := by rw [abs_mul,hsign,one_mul]
      _ ≤ _ := hE
    rw [pow_add] at hpow
    dsimp only [Prod.snd]
    linarith only [(le_abs_self _).trans habs,mul_le_mul_of_nonneg_right hpow he]
  have herr : (∑ i∈up_pairs D y, (2:ℝ)^smallPrimes.card*((2:ℝ)^i.2.primeFactors.card*E)) ≤
      smallCost*Z*(1+Real.log Z)^2*E := by
    rw [up_pairs,sum_product]
    simp only [←mul_sum,←sum_mul,sum_const,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sumD he)
      (by unfold smallCost; positivity : 0 ≤ smallCost)
    dsimp only [smallCost,S] at h ⊢
    simp only [Nat.cast_ofNat] at h
    convert h using 1 <;> ring
  have weights := sum_le_sum delta
  rw [sum_add_distrib] at weights
  simp_rw [←mul_assoc (coeff _) (density _ _)] at weights
  rw [←sum_mul,up_coefficient_mass] at weights
  have hsift := weighted_upper A w g hw D hy
  have hV := (show (0:ℝ)≤(1/3:ℝ)^smallPrimes.card by positivity).trans (Vsmall_ge_const N)
  have upper := mul_le_mul_of_nonneg_left (Gbig_upper (n:=N) hy hD hratio) hV
  have hu := mul_le_mul_of_nonneg_right upper hm
  linarith only [hu,weights,hsift,herr]

#print axioms combined_lower_precise
#print axioms combined_upper
"""
emit('FineBetaWeights',['FineBeta','DoubleChenBetaWeights'],lower+upper)

