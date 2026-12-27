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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprIqMask HumaDutGprIqLayout HumaDutGprIqRead HumaDutGprIqWrite
 HumaDutGprIqStage HumaDutGprIqActive HumaDutGprIqFf HumaDutGprIqEdge HumaDutGprOpIqPacket
 HumaDutGprOpIqRoute HumaDutGprOpIq.

From Huma Require Import HumaDutCsrPathIqFf HumaDutGprIqHistory.
Module CsrPathIq.
Import WbRobRetained MatchTree MatchExtract GprIqLayout GprIqMask GprIqStage CsrPathIqFf.
Definition same u v:=forall p,cut u (start p) (width p)=cut v (start p) (width p).
Lemma trans u v w : same u v -> same v w -> same u w.
Proof. intros X Y p. now rewrite X,Y. Qed.
Lemma metadata st a p : let z:=contents st (merged_bus a) in
 cut z (start p) (width p)=cut (word st (id (source a))) (start p) (width p).
Proof.
 intros z. unfold z,merged_bus. cbn [contents width_of_tree].
 change (cut (parts (cut (word st (id (source a))) 70 95)
   (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 95 70)
   (start p) (width p)=cut (word st (id (source a))) (start p) (width p)).
 unfold cut at 1. rewrite StqWrite.cut_split by (destruct p;cbn [start width];lia).
 destruct p;cbn [start width].
 - change (StqWrite.cut (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 19 7=cut (word st (id (source a))) 19 7).
   rewrite StqWrite.cut_split by lia. exact (nested (word st (id (source a))) 0 38 19 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - change (StqWrite.cut (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 26 12=cut (word st (id (source a))) 26 12).
   rewrite StqWrite.cut_split by lia. exact (nested (word st (id (source a))) 0 38 26 12 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 5 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 44 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 48 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - change (StqWrite.cut (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 0 5=cut (word st (id (source a))) 0 5).
   rewrite StqWrite.cut_split by lia. exact (nested (word st (id (source a))) 0 38 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Theorem step init env s j i :
 DutTrace.legal init env s (S j) -> (i<64)%nat ->
 let st:=fst (s j) in flag st PhysicalGuard.running=true ->
 same (held (fst (s (S j))) i)
  (if active st i then word st (id (fresh i)) else held st i).
Proof.
 intros L I st R.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 pose proof (proj2 (Retire.reset_path _ _ _ H B)) as Z. fold st in Z.
 unfold flag,word in R. rewrite Z in R.
 destruct (MatchDecodeBus.powered _) eqn:E;[|discriminate].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (verified _ I) as (T & W & D & F & V).
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ H B F ltac:(lia)
   (evaluate _ _ _ H V)) as A.
 destruct (fields _ I) as [Good Width].
 pose proof (evaluate _ _ _ H Good) as Old. rewrite Width in Old.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ T) (PhysicalPc.get d st H _ _ _ _ W) Old)) as M.
 intro p. rewrite (sampled _ _ _ _ _ J U I). fold st.
 rewrite A. pose proof (metadata st (cell i) p) as Y. rewrite M in Y. exact Y.
Qed.


Lemma keep init env s t j i :
  DutTrace.legal init env s j -> GprIqHistory.bound s t j i ->
  (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
  same (held (fst(s j)) i) (held (fst(s (S(S t)))) i).
Proof.
 induction j as [|j IH]; intros L (B&I&P) R; [lia|].
 destruct (Nat.eq_dec j (S t)) as [E|N].
 - subst. unfold same. auto.
 - pose proof (step init env s j i L I (R j ltac:(lia))) as C.
   rewrite (P j ltac:(lia)) in C. eapply trans;[exact C|].
   apply IH;[exact (DutEdge.previous _ _ _ _ L)| |intros;apply R;lia].
   split;[lia|]. split;[exact I|]. intros;apply P;lia.
Qed.

Definition arrived (s:nat->IFF) t m j k :=
 exists p,GprOpIqRoute.owns (fst(s(S t))) m p /\
 same (word (fst(s j)) k) (GprOpIqPacket.payload (word (fst(s(S t))) (GprOpIqRoute.port p))).
Lemma traced init env s t m j k :
 DutTrace.legal init env s j ->
 (forall q,(S t<=q<j)%nat -> flag (fst (s q)) PhysicalGuard.running=true) ->
 GprIqHistory.route s t m j k -> arrived s t m j k.
Proof.
 intros L Run (i&p&l&B&L6&->&O&Put&Take). exists p. split;[exact O|].
 pose proof (proj1 B) as T. pose proof (proj1 (proj2 B)) as I.
 pose proof (prefix _ _ _ _ (S(S t)) L T) as K.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d H].
 pose proof (GprIqActive.fire d _ i p H I Put) as A.
 pose proof (step _ _ _ _ _ K I (Run (S t) ltac:(lia))) as C.
 rewrite A in C. unfold GprIqStage.fresh in C. rewrite (GprIqWrite.write _ _ _ _ H I Put) in C.
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 rewrite (GprIqRead.read _ _ _ _ J L6 Take). exact (trans _ _ _ (keep _ _ _ _ _ _ L B Run) C).
Qed.

End CsrPathIq.
