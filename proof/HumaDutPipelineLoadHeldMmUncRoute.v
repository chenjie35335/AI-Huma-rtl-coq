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
From Huma Require Import HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge.
Module PipelineLoadHeldMmUncRoute.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmLdq.
Lemma read d st (H:observed d st):fires st -> word st 157109=code st.
Proof.
 intros [_ A0].
 assert (D0:drives (L 157106 620 821) 1 (VExprCond (node 157072) (RV.lit 1 0) (node 157084))) by (vm_compute;reflexivity).
 assert (C0:atwidth (L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (R0:atwidth (L 157084 383 732) 1) by (vm_compute;repeat constructor;discriminate).
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D0 (tap_bit _ _ H _ _ _ C0)
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ R0)) as M0. cbv [id] in M0.
 assert (F:flag st 157072=false).
 { unfold flag in A0. rewrite M0 in A0. destruct (flag st 157072);[discriminate A0|reflexivity]. }
 assert (C:atwidth (L 157072 619 337) 1) by (vm_compute;repeat constructor;discriminate).
 assert (R:atwidth (L 157086 573 412) 3) by (vm_compute;repeat constructor;discriminate).
 assert (B:atwidth (L 157114 381 565) 1) by (vm_compute;repeat constructor;discriminate).
 assert (E:atwidth (L 249030 857 963) 3) by (vm_compute;repeat constructor;discriminate).
 assert (X:proper 3 (t (L 157078 104 997) 166 52)) by (vm_compute;repeat constructor;discriminate).
 assert (Y:proper 3 (t (L 129149 570 629) 185 135)) by (vm_compute;repeat constructor;discriminate).
 assert (D:drives (L 157109 620 824) 3 (VExprCond (node 157072) (tap_expr 3 (t (L 157078 104 997) 166 52)) (node 157086))) by (vm_compute;reflexivity).
 assert (G:drives (L 157086 573 412) 3 (VExprCond (node 157114) (tap_expr 3 (t (L 129149 570 629) 185 135)) (node 249030))) by (vm_compute;reflexivity).
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) D (tap_bit _ _ H _ _ _ C)
   (good_tap _ _ H 3 _ ltac:(lia) X) (PhysicalPc.get _ _ H _ _ _ _ R)) as M.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) G (tap_bit _ _ H _ _ _ B)
   (good_tap _ _ H 3 _ ltac:(lia) Y) (PhysicalPc.get _ _ H _ _ _ _ E)) as N.
 cbv [id] in M,N. rewrite M,F,N. reflexivity.
Qed.
Definition last (s:nat->IFF) u v:=(v<=u)%nat /\ flag (fst(s v)) 157114=true /\
 forall r,(v<r<=u)%nat -> flag (fst(s r)) 157114=false.
Lemma unique s u a b:last s u a -> last s u b -> a=b.
Proof.
 intros [A [B C]] [D [E F]]. destruct (Nat.lt_trichotomy a b) as [T|[T|T]];[|exact T|].
 - rewrite (C b ltac:(lia)) in E. discriminate E.
 - rewrite (F a ltac:(lia)) in B. discriminate B.
Qed.
Theorem latest init env s u:DutTrace.legal init env s u -> (0<u)%nat -> fires (fst(s u)) ->
 exists v,last s u v /\ code (fst(s u))=ExLoadAgUpdate.stored (fst(s v)) (idx (fst(s v))).
Proof.
 induction u as [|p IH];intros L P F;[lia|].
 destruct (flag (fst(s(S p))) 157114) eqn:X.
 - exists (S p). split;[split;[lia|split;[exact X|intros;lia]]|exact (fresh _ _ _ _ L X)].
 - destruct (Frame.at_edge _ _ _ _ L) as [g H].
   destruct (prior _ _ H F X) as [A B].
   destruct (PipelineLoadHeldMmUncEdge.step _ _ _ _ L A B) as [T [R [W Y]]].
   pose proof (DutEdge.previous _ _ _ _ L) as M.
   destruct (IH M T (conj R W)) as [v [[U [K G]] E]].
   exists v. split.
   + split;[lia|split;[exact K|]]. intros r J. destruct (Nat.eq_dec r (S p)) as [->|D];[exact X|apply G;lia].
   + destruct (Frame.at_edge _ _ _ _ M) as [d V]. rewrite <-E,<- (read _ _ V (conj R W)).
     unfold code. rewrite X. exact Y.
Qed.
End PipelineLoadHeldMmUncRoute.
