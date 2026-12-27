From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLine HumaDutWbRobMask
  HumaDutLoadAddress.
From Huma Require Import HumaDutWbRobStep HumaDutWbRobPending HumaDutWbRobRest HumaDutWbRobCapture HumaDutWbRobEdge HumaDutReclaim HumaDutCapture HumaDutRobDoneIndex HumaDutMatchFtqLogic.
From Huma Require Import HumaDutStqFastTypeQBFBits HumaDutWbRobReflect HumaDutResultCheck HumaDutStqFastTypeQPulse HumaDutStq HumaDutStqUpdate.
Module StqFastTypeQBFCert.
Import WbRob WbRobMask WbRobStep Select.
Local Notation net := (row_at cells).

Import StqFastTypeQBFBits WbRobRest WbRobReflect.
Definition fresh (k:nat):=match k with
 | O =>node 282592 | 1%nat=>node 282565 | 2%nat=>node 282538 | 3%nat=>node 282514
 | 4%nat | 5%nat | 6%nat=>StqUpdate.slice (StqFastTypeQPulse.field (k-4)) 166 162 1
 | _=>RV.lit 1 0 end.
Definition check f src s v:=drives_b f (c (updated s)) 1 (VExprBinOp VBinBOr (old src) v).
Fixpoint prefix f src ss:=match ss with
 | []=>true | s::ts=>check f src s (RV.lit 1 0) && prefix f (Next (out s)) ts end.
Fixpoint tail_bits f k l us:=match us with
 | []=>true | u::vs=> check f (Next l) (port u) (fresh k) && tail_bits f (S k) (out (port u)) vs end.
Definition store_pf r:=c (flags (init r)).
Definition rhs t:=RV.resize 1 (tap_expr 1 (ReadZero.t (gated t) 146 13)).
Definition wired (f:lookup_fn) n :=
 let r:=WbRobPending.entry n in let t:=WbRobEdge.entry n in let g:=store_pf r in
 (id g=?RobIndex.phy_idx n+3) &&
 (match f (ReadZero.page g) (idx g) with
 | Some (RV.Eqn j w true None v)=>(j=?id g)&&(w=?1)&&same v (rhs t)
 | _=>false end) &&
 prefix f (Start (init r)) (stages r) && tail_bits f O (first t) (suffix t).
Definition pages:=[8;9;10;390;391;410;411;426;427;442;443;454;455;466;467;522;532;533;563;564;575;576;619;620;641;642;649;650;754;766;767;777;778;780;781;863;864;865]%nat.
Definition cache_mask:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 866).
Definition memo:=ResultCheck.cache cache_mask.
Lemma cert: (let f:=ResultCheck.cache cache_mask in forallb (wired f) (seq 0 128))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma each n:(n<128)%nat ->
 let r:=WbRobPending.entry n in let t:=WbRobEdge.entry n in let g:=store_pf r in
 id g=RobIndex.phy_idx n+3 /\
 row_at cells (ReadZero.page g) (idx g)=Some (RV.Eqn (id g) 1 true None (rhs t)) /\
 prefix memo (Start (init r)) (stages r)=true /\ tail_bits memo O (first t) (suffix t)=true.
Proof.
 intros N r t g. pose proof (proj1 (forallb_forall _ _) cert n ltac:(apply in_seq;lia)) as Q.
 unfold wired in Q. cbv zeta in Q. rewrite !andb_true_iff in Q. destruct Q as [[[A B] C] D].
 split;[apply Z.eqb_eq;exact A|]. split;[|exact (conj C D)].
 fold r t g in B. rewrite ResultCheck.cache_ok in B.
 destruct (row_at cells (ReadZero.page g) (idx g)) as [[j w [] [a|] v]|];try discriminate.
 rewrite !andb_true_iff in B. destruct B as [[X Y] Z]. apply Z.eqb_eq in X,Y.
 apply sound in Z. now rewrite X,Y,Z.
Qed.
Lemma checked src s v : check memo src s v=true ->
 drives (c (updated s)) 1 (VExprBinOp VBinBOr (old src) v).
Proof.
 intro X. apply drives_ok in X. unfold eqn_at,memo in X. rewrite ResultCheck.cache_ok in X. exact X.
Qed.
End StqFastTypeQBFCert.
