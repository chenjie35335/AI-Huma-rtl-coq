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
From Huma Require Import HumaDutArbGate HumaDutExMulMask HumaDutNpcDeepLdIqTree.
Module NpcDeepLdIqRoute.
Import MatchTree NpcDeepLdIqTree.
Definition enabled st s:=flag st (id (gate s)).
Fixpoint selected st m r :=
 match r with
 | Initial s=>enabled st s=Nat.eqb m 0
 | More _ s t=>selected st m t /\ enabled st s=Nat.eqb m (count t)
 end.
Definition port j:=id (top (route j)).
Definition owns st m j := (j<6)%nat /\ selected st m (route j).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 168).
Lemma expand : ExMulMask.expand d st 168 fill168.
Proof.
 intros e b T.
 pose proof (ArbGate.expand d st e b T) as V.
 pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) V V) as P.
 pose proof (Pack.evaluate_join d st 64 _ _ _ _ ltac:(lia) P P) as Q.
 pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as A.
 pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) A A) as B.
 pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) B B) as C.
 pose proof (join_value d st 8 32 _ _ _ _ ltac:(lia) ltac:(lia) C V) as R.
 pose proof (join_value d st 40 128 _ _ _ _ ltac:(lia) ltac:(lia) R Q) as S.
 destruct b;exact S.
Qed.
Lemma leaf s i :
 (i<8)%nat -> gate_ok (WbRobMask.cache ctrl) i s=true ->
 G (op (masked s)) (if enabled st s then contents st (bus i) else 0).
Proof.
 intros I T. unfold gate_ok in T. apply andb_true_iff in T as [B D].
 pose proof (tap_bit d st H _ _ _ (GprPositiveMask.width _ _ _ B)) as A.
 pose proof (expand (op (gate s)) (enabled st s) A) as M.
 pose proof (evaluate _ _ _ H (well_bus _ I)) as X.
 rewrite (proj1 (wires _ I)) in X. destruct X as [U E].
 assert (R:0<=(if enabled st s then contents st (bus i) else 0)<2^168) by (destruct (enabled _ _);lia).
 split;[exact R|]. apply (Frame.compute _ _ H _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ D)).
 apply Pack.resize_same;[lia|exact R|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite E,M.
 change (Sret (HMapBits (szBAnd (Build_SZ (contents st (bus i)) 168 false)
    (Build_SZ (if enabled st s then 2^168-1 else 0) 168 false))) =
    value 168 (if enabled st s then contents st (bus i) else 0)).
 destruct (enabled st s).
 - rewrite (Pack.mask 168 _ ltac:(lia) U). reflexivity.
 - unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
   rewrite !Z.mod_0_l,Z.land_0_r by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma merge_right l a b x : drives l 168 (VExprBinOp VBinBOr (op a) (op b)) ->
 G (op a) 0 -> G (op b) x -> G (op l) x.
Proof.
 intros T [_ P] [X Q]. split;[exact X|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact X|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
 change (Sret (HMapBits (szBOr (Build_SZ 0 168 false) (Build_SZ x 168 false))) = value 168 x).
 unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
 rewrite Z.max_id,!Z.mod_0_l,Z.lor_0_l,!Z.mod_mod,(Z.mod_small _ _ X) by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma chain_value m r :
 (count r<=8)%nat -> check (WbRobMask.cache ctrl) r=true -> selected st m r ->
 G (op (top r)) (if Nat.ltb m (count r) then contents st (bus m) else 0).
Proof.
 induction r as [s|l s t IH];cbn [top check count selected].
 - intros _ D M. pose proof (leaf _ O ltac:(exact (Nat.lt_0_succ 7)) D) as X.
   rewrite M in X. replace (Nat.ltb m 1) with (Nat.eqb m 0) by (destruct m;reflexivity).
   destruct (Nat.eqb m 0) eqn:B;[apply Nat.eqb_eq in B;subst m|];exact X.
 - rewrite !andb_true_iff. intros N [[A B] C] [Y E].
   pose proof (IH ltac:(lia) A Y) as X.
   pose proof (leaf s (count t) ltac:(lia) B) as Z. rewrite E in Z.
   pose proof (GprPositiveMask.extract _ _ _ _ C) as T.
   destruct (Nat.eqb m (count t)) eqn:F.
   + apply Nat.eqb_eq in F. subst m. rewrite Nat.ltb_irrefl in X.
     rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)).
     exact (merge_right _ _ _ _ T X Z).
   + apply Nat.eqb_neq in F.
     replace (Nat.ltb m (S (count t))) with (Nat.ltb m (count t))
       by (apply Bool.eq_iff_eq_true;rewrite !Nat.ltb_lt;lia).
     exact (ExMulMask.merge d st H 168 _ _ _ _ ltac:(lia) T X Z).
Qed.
Theorem forwarded m j : (m<8)%nat -> owns st m j ->
 word st (port j)=contents st (bus m).
Proof.
 intros I [J S]. destruct (checked_route _ J) as [U D].
 pose proof (chain_value m (route j) ltac:(lia) D S) as G0.
 rewrite U,(proj2 (Nat.ltb_lt _ _) I) in G0. exact (MatchFtqBus.same _ _ _ _ _ G0).
Qed.
End Circuit.
End NpcDeepLdIqRoute.
