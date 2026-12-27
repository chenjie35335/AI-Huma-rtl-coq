From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmReduce
 HumaDutPipelineLoadHeldMmLdq HumaDutCapture HumaDutNpcDeepLdIqLsuSticky.
Import NativeStore PipelineLoadHeldMmReq.
From Huma Require Import HumaDutPipelineLoadHeldMmUncFinal HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge
 HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmFlag HumaDutLdOwnerUpdate.
Module PipelineLoadHeldMmControl.
Import NpcDeepLdEligible PipelineLoadHeldMmFlag.
Definition address q:=nth (Z.to_nat q) slots (go (route q)).
Definition cmp q:=if q=?0 then VExprUniOp VUniNot (node 249031)
 else VExprBinOp VBinEq (node 249031) (RV.lit 6 q).
Lemma check:let f:=ResultCheck.cache table in forallb (fun n=>let q:=Z.of_nat n in
 drive f (address q) 1 (cmp q)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decode d st q:observed d st -> 0<=q<64 -> flag st (id (address q))=true -> word st 249031=q.
Proof.
 intros H Q Y.
 pose proof (proj1 (forallb_forall _ _) check (Z.to_nat q) ltac:(apply in_seq;lia)) as T.
 cbv beta zeta in T. rewrite Z2Nat.id in T by lia. apply drive_ok in T.
 assert (W:atwidth (L 249031 857 964) 6) by (vm_compute;repeat constructor;discriminate).
 destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [B R]. cbv [id] in B,R. unfold rd in R.
 assert (E:PhysicalGuard.read d st (id (address q)) (word st 249031=?q)).
 { apply (compute _ _ H _ _ _ _ _ _ T). unfold cmp,ev,RV.resize,RV.cast,node.
   destruct (Z.eqb_spec q 0) as [->|N];cbn [evalExpr];rewrite R.
   - set (x:=word st 249031) in *. change (value 1 (Z.land ((Z.b2z ((x mod 2^6) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))). rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity.
   - change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((word st 249031 mod 2^6)=?(q mod 2^6)))))=
       value 1 (Z.b2z (word st 249031=?q))).
     rewrite (Z.mod_small _ _ B),(Z.mod_small q (2^6) ltac:(lia)). destruct (_=?_);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ E) in Y. exact (proj1 (Z.eqb_eq _ _) Y).
Qed.
Lemma control d st q:observed d st -> 0<=q<64 -> PipelineLoadWordMux.device st q=true ->
 flag st 249033=true /\ flag st 249032=true /\ word st 249031=q.
Proof.
 intros H Q Y.
 pose proof checked as X. cbv zeta in X. destruct (andb_prop _ _ X) as [X1 T].
 pose proof (proj1 (forallb_forall _ _) T (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold NpcDeepLdEligible.check in V. rewrite Z2Nat.id in V by lia. cbv zeta in V.
 rewrite !andb_true_iff in V. destruct V as [[[[[[[[[_ _] _] _] _] G] M] _] _] _].
 pose proof wiring as W. cbv zeta in W. do 5 (apply andb_prop in W as [W ?]).
 rename W into I, H0 into E, H1 into D, H2 into C, H3 into B, H4 into A.
 pose proof (proj1 (forallb_forall _ _) I (Z.to_nat q) ltac:(apply in_seq;lia)) as J.
 unfold entry in J. rewrite Z2Nat.id in J by lia. cbv zeta in J. apply andb_prop in J as [K U]. apply andb_prop in K as [Z0 K].
 pose proof (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ E)
  (tap_bit _ _ H _ _ _ (width_ok _ _ _ C)) (tap_bit _ _ H _ _ _ (width_ok _ _ _ B))) as P.
 pose proof (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ D) P
  (tap_bit _ _ H _ _ _ (width_ok _ _ _ A))) as R.
 pose proof (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ U) R
  (tap_bit _ _ H _ _ _ (width_ok _ _ _ K))) as S0.
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ M) S0
  (tap_bit _ _ H _ _ _ (width_ok _ _ _ Z0)))) as S1.
 unfold PipelineLoadWordMux.device in Y. rewrite S1 in Y.
 apply andb_prop in Y as [Y _]. apply andb_prop in Y as [Y Yq].
 apply andb_prop in Y as [Y Yl]. apply andb_prop in Y as [_ Yv].
 exact (conj Yv (conj Yl (decode _ _ _ H Q Yq))).
Qed.
End PipelineLoadHeldMmControl.
