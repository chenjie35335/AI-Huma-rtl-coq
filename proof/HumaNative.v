(* Index into actual decoded pages. Extract the priority comparisons
   without computing the 362k-entry declaration map. *)
From Coq Require Import Lia List ZArith PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaRTLIL HumaCircuit.
From Huma Require Import HumaDutTrace.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Definition row_at (ps : list PrimString.string) (p n : nat) :=
  match nth_error ps p with
  | Some page =>
      match RV.decode page with Some rows => nth_error rows n | _ => None end
  | None => None
  end.

Definition connects (d : Decls) (s : State) (ps : list PrimString.string) :=
  forall p n e, row_at ps p n = Some e -> RV.clocked e = false ->
    sfind (RV.lhs e) s = evalExpr d fmapEmpty [] s HMapEmpty (RV.rhs e).

Definition one x := Sret (HMapBits (Build_SZ x 1 false)) : trsOk State.
Definition node (k : Z) : RV.expr := VExprId k.
Definition low k n : RV.expr :=
  VExprPriSelectConstRange (node k) (RV.num (n-1)) (RV.num 0).
Definition eqn k e := RV.Eqn k 1 false None (RV.resize 1 e).
Definition test a b : RV.expr := VExprBinOp VBinEq a b.

Section Projection.
Variables (d : Decls) (s : State).
Let eval := evalExpr d fmapEmpty [] s HMapEmpty.
Definition same a b := exists x y,
  eval a = Sret x /\ eval b = Sret y /\ szNorm (hbits x) = szNorm (hbits y).

Lemma compare_pass a b : same a b -> eval (RV.resize 1 (test a b)) = one 1.
Proof.
  intros [x [y [A [B E]]]].
  unfold eval, RV.resize, RV.cast, test. cbn [evalExpr sfbits]. fold eval.
  rewrite A, B.
  change (eval (RV.resize 1 (RV.lit 1 (Z.b2z (szNorm (hbits x) =? szNorm (hbits y))))) = one 1).
  rewrite E, Z.eqb_refl. reflexivity.
Qed.

Lemma zero_pass a :
  (exists v, eval a = Sret v /\ szNorm (hbits v) = 0) ->
  eval (RV.resize 1 (VExprUniOp VUniNot a)) = one 1.
Proof.
  intros [v [A Z]]. unfold eval, RV.resize, RV.cast.
  cbn [evalExpr sfbits]. fold eval. rewrite A.
  change (eval (RV.resize 1 (RV.lit 1 (Z.b2z (szNorm (hbits v) =? 0)))) = one 1).
  rewrite Z. reflexivity.
Qed.

Definition boundary (e : RV.expr) :=
  match e with
  | VExprBinOp VBinEq a b => same a b
  | VExprUniOp VUniNot a => exists v, eval a = Sret v /\ szNorm (hbits v) = 0
  | _ => False
  end.
Lemma boundary_pass e : boundary e -> eval (RV.resize 1 e) = one 1.
Proof.
  destruct e; try exact (False_rect _).
  - match goal with op : VUniOp |- _ => destruct op end;
      try exact (False_rect _). apply zero_pass.
  - match goal with op : VBinOp |- _ => destruct op end;
      try exact (False_rect _). apply compare_pass.
Qed.

Hypotheses (C : connects d s cells) (O : connects d s outputs).
Lemma projected i p n k g v e :
  nth_error checker_ports i = Some [(g,v)] ->
  row_at cells p n = Some (eqn k e) ->
  row_at outputs 0 (2*i+1) = Some (eqn v (node k)) ->
  wfind d [] s HMapEmpty k = sfind k s ->
  (DutTrace.signal s g 1 1 -> boundary e) ->
  Forall (DutTrace.guarded s) (nth i checker_ports []).
Proof.
  intros I F T R H.
  rewrite (nth_error_nth _ _ [] I). constructor; [|constructor].
  intro A. split; [change (0 <= 1 < 2); lia|].
  pose proof (C _ _ _ F eq_refl) as E.
  change (sfind k s = eval (RV.resize 1 e)) in E.
  rewrite (boundary_pass e (H A)) in E.
  pose proof (O _ _ _ T eq_refl) as U.
  change (sfind v s = eval (RV.resize 1 (node k))) in U.
  change (sfind v s = one 1). rewrite U.
  unfold eval, RV.resize, RV.cast, node. cbn [evalExpr]. now rewrite R,E.
Qed.
End Projection.

(* Physical pin pairs for memory, PC, exceptions, privilege and GPRs.
   The selected fields are the actual node IDs before each comparison.
   Each index is checked against both the output page and its driver. *)
Definition pin_pair (i : nat) : option (nat * nat * Z * Z * Z * RV.expr) :=
  match i with
  | 17%nat => Some (832%nat,338%nat,103115,362380,362381,test (node 103897) (node 100077))
  | 18%nat => Some (832%nat,336%nat,103125,362382,362383,test (node 103987) (node 100103))
  | 19%nat => Some (832%nat,340%nat,103147,362384,362385,test (node 103928) (node 100095))
  | 20%nat => Some (286%nat,83%nat,103171,362386,362387,test (node 103961) (low 100027 6))
  | 21%nat => Some (832%nat,341%nat,103176,362388,362389,test (node 103992) (node 100104))
  | 22%nat => Some (286%nat,78%nat,103196,362390,362391,test (node 104019) (low 100016 6))
  | 23%nat => Some (827%nat,570%nat,103207,362392,362393,VExprUniOp VUniNot (node 207875))
  | 24%nat => Some (837%nat,659%nat,103229,362394,362395,test (node 104644) (node 100238))
  | 25%nat => Some (832%nat,477%nat,103231,362396,362397,test (node 232765) (node 100663))
  | 26%nat => Some (833%nat,200%nat,103254,362398,362399,test (node 232766) (node 103245))
  | 27%nat => Some (837%nat,660%nat,103265,362400,362401,test (node 105531) (node 100464))
  | 28%nat => Some (115%nat,3%nat,103286,362402,362403,test (node 105616) (node 232775))
  | 29%nat => Some (0%nat,352%nat,103315,362404,362405,test (RV.lit 32 0) (RV.lit 32 0))
  | 30%nat => Some (0%nat,352%nat,103315,362406,362407,test (RV.lit 32 0) (RV.lit 32 0))
  | 31%nat => Some (0%nat,352%nat,103315,362408,362409,test (RV.lit 32 0) (RV.lit 32 0))
  | 32%nat => Some (115%nat,2%nat,103337,362410,362411,test (node 105559) (node 232771))
  | 33%nat => Some (837%nat,656%nat,103556,362412,362413,test (node 105585) (node 100484))
  | 34%nat => Some (833%nat,33%nat,103350,362414,362415,test (node 105732) (node 100534))
  | 35%nat => Some (833%nat,160%nat,103365,362416,362417,test (node 105691) (node 100512))
  | 36%nat => Some (833%nat,43%nat,103385,362418,362419,test (RV.lit 32 0) (node 100524))
  | 37%nat => Some (835%nat,210%nat,103579,362420,362421,test (node 105792) (node 100545))
  | 38%nat => Some (835%nat,209%nat,103558,362422,362423,test (node 105675) (node 100508))
  | 39%nat => Some (837%nat,655%nat,103416,362424,362425,test (node 105740) (node 100542))
  | 40%nat => Some (837%nat,657%nat,103439,362426,362427,test (node 105766) (node 100543))
  | 41%nat => Some (840%nat,242%nat,103447,362428,362429,test (node 105805) (node 100551))
  | 42%nat => Some (833%nat,162%nat,103451,362430,362431,test (node 105624) (node 100485))
  | 43%nat => Some (833%nat,163%nat,103471,362432,362433,test (node 105650) (node 100494))
  | 44%nat => Some (833%nat,45%nat,103490,362434,362435,test (RV.lit 32 0) (node 100628))
  | 45%nat => Some (837%nat,658%nat,103501,362436,362437,test (node 106519) (node 100656))
  | 46%nat => Some (833%nat,44%nat,103502,362438,362439,test (node 106457) (node 100618))
  | 47%nat => Some (837%nat,654%nat,103525,362440,362441,test (node 106513) (node 100646))
  | 48%nat => Some (840%nat,243%nat,103539,362442,362443,test (node 106546) (node 100661))
  | 49%nat => Some (837%nat,656%nat,103556,362444,362445,test (node 105585) (node 100484))
  | 50%nat => Some (835%nat,209%nat,103558,362446,362447,test (node 105675) (node 100508))
  | 51%nat => Some (835%nat,210%nat,103579,362448,362449,test (node 105792) (node 100545))
  | 52%nat => Some (833%nat,46%nat,103588,362450,362451,test (node 106483) (node 100633))
  | 53%nat => Some (833%nat,47%nat,103611,362452,362453,test (node 106574) (node 100662))
  | 54%nat => Some (833%nat,35%nat,103612,362454,362455,test (RV.lit 32 0) (node 100566))
  | 55%nat => Some (833%nat,36%nat,103627,362456,362457,test (RV.lit 32 0) (node 100570))
  | 56%nat => Some (833%nat,37%nat,103640,362458,362459,test (RV.lit 32 0) (node 100577))
  | 57%nat => Some (833%nat,38%nat,103663,362460,362461,test (RV.lit 32 0) (node 100593))
  | 58%nat => Some (833%nat,39%nat,103667,362462,362463,test (RV.lit 32 0) (node 100600))
  | 59%nat => Some (833%nat,40%nat,103676,362464,362465,test (RV.lit 32 0) (node 100602))
  | 60%nat => Some (833%nat,41%nat,103693,362466,362467,test (RV.lit 32 0) (node 100603))
  | 61%nat => Some (833%nat,42%nat,103714,362468,362469,test (RV.lit 32 0) (node 100606))
  | 62%nat => Some (190%nat,212%nat,103725,362470,362471,VExprUniOp VUniNot (node 104712))
  | 63%nat => Some (821%nat,496%nat,103746,362472,362473,test (node 104672) (node 100686))
  | 64%nat => Some (190%nat,244%nat,103774,362474,362475,VExprUniOp VUniNot (node 104732))
  | 65%nat => Some (440%nat,575%nat,103792,362476,362477,test (node 104682) (node 100701))
  | 66%nat => Some (190%nat,245%nat,103821,362478,362479,test (node 104712) (node 104732))
  | 67%nat => Some (843%nat,582%nat,103846,362480,362481,test (node 207928) (node 207943))
  | 68%nat => Some (843%nat,478%nat,103879,362482,362483,test (node 104781) (node 100712))
  | 69%nat => Some (845%nat,61%nat,103883,362484,362485,test (node 104791) (low 99998 32))
  | 70%nat => Some (846%nat,192%nat,103885,362486,362487,test (node 104791) (node 208363))
  | _ => None
  end.

Definition tagged i :=
  match pin_pair i with
  | Some (p,n,k,g,v,e) =>
      nth_error checker_ports i = Some [(g,v)] /\
      row_at cells p n = Some (eqn k e) /\
      row_at outputs 0 (2*i+1) = Some (eqn v (node k))
  | None => False
  end.

Theorem pairs_exact i : (17 <= i <= 70)%nat -> tagged i.
Proof.
  intro L. assert (B : (i = 17 + (i - 17))%nat) by lia. rewrite B.
  assert (R : (i - 17 <= 53)%nat) by lia. revert R. generalize (i - 17)%nat.
  intro j. do 54 (destruct j as [|j]; [intros _; vm_compute; repeat split|]).
  lia.
Qed.

Definition port_observation d s i :=
  match pin_pair i with
  | Some (_,_,k,g,_,e) =>
      wfind d [] s HMapEmpty k = sfind k s /\
      (DutTrace.signal s g 1 1 -> boundary d s e)
  | None => False
  end.

Theorem priority_ports d s i :
  connects d s cells -> connects d s outputs ->
  (17 <= i <= 70)%nat -> port_observation d s i ->
  Forall (DutTrace.guarded s) (nth i checker_ports []).
Proof.
  intros C O L. pose proof (pairs_exact i L) as H.
  unfold port_observation, tagged in *.
  destruct (pin_pair i) as [[[[[[p n] k] g] v] e]|]; [|contradiction].
  destruct H as [I [F T]]. intros [R P].
  exact (projected _ _ C O _ _ _ _ _ _ _ I F T R P).
Qed.
Print Assumptions priority_ports.
