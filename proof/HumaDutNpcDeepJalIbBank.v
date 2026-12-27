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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout.
Import NpcDeepJalIbLayout.
Module NpcDeepJalIbBank.
Definition wired i a w o:=Capture.ff w (tap_at i a w) (sample i o).
Lemma bank i a w o : 0<w -> 0<=o -> o+w<=43 -> drives (latch i) 43 (driver i) ->
 ff (WbRobMask.cache pages) i a w o=true -> wired i a w o.
Proof.
 intros W O R D. unfold ff. cbv zeta. rewrite WbRobMask.cache_ok.
 assert (eval:forall e r l w,
  (match r with
   | Some (RV.Eqn k u true None x)=> (k=?l) && (u=?w) && same x e
   | _=>false end)=true -> r=Some (RV.Eqn l w true None e)).
 { intros e [[k u b m x]|] l z;[destruct b,m|];try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. apply WbRobReflect.sound in X. now subst x. }
 intro V0. pose proof (eval (RV.resize w (tap_expr w (sample i o))) (row_at cells 858 (Z.to_nat (base i+a-249543))) (base i+a) w V0) as T.
 unfold wired,Capture.ff,Capture.len,Capture.rhs,Capture.shifted,tap_at,sample. cbn [offset Bus.size Bus.page Bus.index key].
 rewrite andb_false_r. split;[reflexivity|]. split;[lia|]. split;[split;[exact (width_of _ _ _ D)|cbn;lia]|exact T].
Qed.
Lemma connected i:(i<64)%nat ->
 drives (latch i) 43 (driver i) /\ atwidth (enable i) 1 /\ atwidth (top (route i)) 43 /\
 valid (stored i) /\ wired i 3 32 11 /\ wired i 0 6 4 /\ wired i 2 3 1.
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) pins _ (proj2 (in_seq 64 0 i) ltac:(lia))) as P.
 unfold check in P. rewrite !andb_true_iff in P. destruct P as (((((((A&B)&C)&D)&E)&F)&G)&J).
 pose proof (eqn _ _ _ _ A) as Lc.
 pose proof (bank i 3 32 11 ltac:(lia) ltac:(lia) ltac:(lia) Lc F) as U.
 pose proof (bank i 0 6 4 ltac:(lia) ltac:(lia) ltac:(lia) Lc G) as V.
 pose proof (bank i 2 3 1 ltac:(lia) ltac:(lia) ltac:(lia) Lc J) as W.
 refine (conj Lc (conj (dimension _ _ _ B) (conj (dimension _ _ _ C) (conj _ (conj U (conj V W)))))).
 assert (Y:forall a w o,wired i a w o -> located 858 (Z.to_nat (base i+a-249543)) (base i+a) w).
 { intros a w o (_&_&_&R). unfold located. cbn [Bus.page Bus.index tap_at key] in R. rewrite R. now split. }
 unfold stored. cbn [valid width].
 assert (Z:forall a w,located 858 (Z.to_nat (base i+a-249543)) (base i+a) w -> proper w (tap_at i a w)).
 { intros a w A0. exact (conj A0 eq_refl). }
 refine (conj _ (conj _ (conj (conj _ (Z _ _ (Y _ _ _ U)))
  (conj _ (conj _ (conj (conj _ (conj _ (conj (conj _ (Z 4 1 (dimension pages (element i 4) 1 D))) (conj _ (Z _ _ (Y _ _ _ V))))))
  (conj _ (conj _ (conj (conj _ (Z _ _ (Y _ _ _ W))) (conj _ (Z 1 1 (dimension pages (element i 1) 1 E))))))))))));lia.
Qed.
End NpcDeepJalIbBank.
