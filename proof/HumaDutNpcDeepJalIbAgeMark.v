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
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutResultCheck.

From Huma Require Import HumaDutNpcDeepJalIbAgeField HumaDutNpcDeepJalIbAgeSample HumaDutStqWrite HumaDutRobDoneHead HumaDutRobDoneRecovery HumaDutCsrIrq.
Import NpcDeepJalIbAgeField.
Module NpcDeepJalIbAgeMark.
Definition src:=Tap 236996 7 None 849 1024.
Definition addr n:=RobHead.dec 7 src (Z.of_nat n).
Definition matchpin n:=VExprBinOp VBinLAnd (node 57664) (op (redirect n)).
Definition update n:=VExprCond (op (mark n)) (RV.lit 1 1) (op (pin n Last)).
Import WbRobMask.
Local Definition drives_b (f:lookup_fn) l w e :=
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j u false None x) => (j =? id l) && (u =? w) && ResultCheck.same x (RV.resize w e)
  | _ => false end.
Local Lemma drives_ok f l w e : drives_b f l w e=true -> eqn_at f l w e.
Proof.
  unfold drives_b,eqn_at. destruct (f _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Definition valid f n:=drives_b f (redirect n) 1 (addr n) &&
 drives_b f (mark n) 1 (matchpin n) &&
 drives_b f (gate n) 1 (update n).
Lemma checked:(let f:=WbRobMask.cache [10;296;297]%nat in forallb (valid f) (seq 0 128))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins n:(n<128)%nat ->
 drives (redirect n) 1 (addr n) /\ drives (mark n) 1 (matchpin n) /\ drives (gate n) 1 (update n).
Proof.
 intro N. assert (I: In n (seq 0 128)) by (apply in_seq;lia). pose proof (proj1 (forallb_forall _ _) checked n I) as T.
 unfold valid in T. apply andb_prop in T as [T C]. apply andb_prop in T as [A B].
 apply drives_ok in A,B,C. unfold WbRobMask.eqn_at in A,B,C.
 rewrite WbRobMask.cache_ok in A,B,C. auto.
Qed.
Lemma marked d st n:observed d st -> (n<128)%nat ->
 flag st (id (mark n))=(flag st 57664 && (RobRecover.redirect st=?Z.of_nat n)).
Proof.
 intros H N. destruct (pins n N) as (A&B&C).
 pose proof (RobHead.test d st H _ _ _ 7 src (Z.of_nat n) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) A) as R.
 exact (ReadRoute.bit_value d st _ _ (CsrIrq.land d st H _ _ _ _ _ _ _ B
   (tap_bit d st H 57664 295 74 ltac:(vm_compute;auto)) R)).
Qed.
Lemma sample init env s j n: DutTrace.legal init env s (S j) -> (n<128)%nat ->
 let st:=fst (s j) in word (fst (s (S j))) (key n Last) =
 if flag st PhysicalGuard.running then
 if WbRobEdge.replaced st n then
 StqWrite.cut (word st (id (WbRobRest.fresh (WbRobEdge.entry n)))) 75 1
 else word st (id (gate n)) else 0.
Proof.
 intros L N st. pose proof (at_n O WbRobEdge.tails n _ Last NpcDeepJalIbAgeField.checked
  (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N)) as [D C].
 rewrite Nat.add_0_l in D,C.
 pose proof (NpcDeepJalIbAgeSample.capture _ _ _ _ n (pin n Last) (gate n) 75 1 L N
    ltac:(lia) ltac:(lia) ltac:(lia) D C) as E.
 rewrite pin_id in E. exact E.
Qed.
End NpcDeepJalIbAgeMark.
