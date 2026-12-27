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

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutGprPermitFlow HumaDutStateNextInput HumaDutStqWrite
 HumaDutRobDoneEnqueue HumaDutRobDoneTally.

From Huma Require Import HumaDutNpcDeepLdIqBusySet HumaDutCsrIrq HumaDutArbKill.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrDest HumaDutNpcDeepLdIqBusySend
 HumaDutCsrPathFreeRetire HumaDutCsrPathFreeOrigin HumaDutCsrPathSnapRepair
 HumaDutCsrPathSnapInvariant HumaDutCsrPathIqOncePool HumaDutCsrPathIqMoveOnly
 HumaDutCsrPathIqPtrFinish HumaDutCsrPathRefConserve HumaDutStqFastTypeQPlain HumaDutFrontRetired
 HumaDutWbRobNonzero HumaDutWbRobOrdinary HumaDutRobDoneSend HumaDutRobDoneDispatch
 HumaDutWbRobEnqueue HumaDutTrace HumaDutEdge HumaDutStateNextSource HumaDutGprPositiveFlow
 HumaDutGprPermitFlow.
Module StqFastTypeQBWakeCsrNonzero.
Import NpcDeepLdIqBusySet NpcDeepLdIqBusySend.
Lemma clean init env s k n :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> CsrPathFreeRetire.clean env s k n.
Proof.
 intros L N. pose proof (FrontRetired.pending _ _ _ _ L N) as P.
 pose proof (CsrPathIqPtrFinish.once _ _ _ _ L N P) as A.
 pose proof (CsrPathIqOncePool.separated _ _ _ _ L N P A) as B.
 pose proof (CsrPathIqMoveOnly.prior _ _ _ _ L N P k ltac:(lia) B) as Q.
 exact (CsrPathSnapInvariant.clean _ _ _ _ n L (or_intror
  (CsrPathSnapRepair.sufficient _ _ _ _ L N P (CsrPathRefConserve.sufficient _ _ _ _ L Q)))).
Qed.
Lemma sent d st i : observed d st -> (i<8)%nat -> flag st (id (en i))=true ->
 RobEnqueue.active st i /\ GprPermitFlow.rb st i=1 /\ snd (StateNextInput.old st i)=0.
Proof.
 intros H I. destruct (wires i I) as (B&C&D&F&G&J&K).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ G (tap_bit _ _ H _ _ _ B) (tap_bit _ _ H _ _ _ D)) as R.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ J (tap_bit _ _ H _ _ _ F)) as V.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ K R V)),!andb_true_iff,negb_true_iff,C.
 intros [[X Y] Z]. split.
 - split;[exact I|]. unfold RobTally.take. rewrite X,(RobSend.ready _ _ H _ I X). reflexivity.
 - split.
   + assert (Q:GprPermitFlow.ren i=235503+35*Z.of_nat i) by (do 8 (destruct i;[reflexivity|]);lia).
     change (StqWrite.cut (word st (GprPermitFlow.ren i)) 0 1=1).
     apply Z.eqb_eq in Y. now rewrite Q,Y.
   + assert (Q:snd (StateNextInput.old st i)=word st (235520+35*Z.of_nat i)) by (do 8 (destruct i;[reflexivity|]);lia).
     rewrite Q. apply Z.eqb_neq in Z. pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ F)) as U. lia.
Qed.
Theorem tag init env s t i : DutTrace.legal init env s (S(S t)) ->
 StqFastTypeQPlain.no_atomic s (S(S t)) -> (i<8)%nat ->
 flag (fst(s(S t))) (id (en i))=true -> word (fst(s(S t))) (235505+35*Z.of_nat i)<>0.
Proof.
 intros L N I F. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (sent _ _ _ H I F) as [A [E Z]].
 pose proof (StateNextSource.hold _ _ _ _ _ P I) as Y.
 rewrite Y in Z. rewrite (GprPermitFlow.latchR _ _ _ _ _ P I) in E.
 assert (W:CsrPathFreeOrigin.writer (WbRobOrdinary.packet s t i)).
 { split;[exact E|]. split;[|exact Z].
   change (GprPositiveFlow.wb GprPositiveFlow.Fp (fst(s t)) i<>1).
   rewrite (StqFastTypeQBWakeCsrDest.clear _ _ _ _ _ (DutEdge.previous _ _ _ _ P) I). discriminate. }
 destruct (CsrPathFreeRetire.allocation _ _ _ _ _ P A W) as [p [T B]].
 set (n:=Z.to_nat (RobDispatch.index (fst(s(S t))) i)).
 assert (X:0<=RobDispatch.index (fst(s(S t))) i<128) by (unfold RobDispatch.index;apply Z.mod_pos_bound;lia).
 assert (U:WbRobEnqueue.targets (fst(s(S t))) n i) by (split;[exact A|unfold n;lia]).
 assert (D:WbRobNonzero.allocated_lane s (S(S t)) n t i).
 { split;[|exact U]. split;[lia|]. split;[exact (proj1 (WbRobEnqueue.selected _ _ n i H ltac:(unfold n;lia) U))|intros u W0;lia]. }
 assert (Q:word (fst(s(S t))) (235505+35*Z.of_nat i)=fst (StateNextInput.old (fst(s(S t))) i)) by (do 8 (destruct i;[reflexivity|]);lia).
 rewrite Q,Y. intro M. exact (clean _ _ _ _ _ L N t i D p T (proj1 B M)).
Qed.
End StqFastTypeQBWakeCsrNonzero.
