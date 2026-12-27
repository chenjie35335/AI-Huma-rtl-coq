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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge.
Import NpcDeepLdIqHistory NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutWbRobTransition HumaDutWbRobFall HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdWindow NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr
 HumaDutStqFastTypeQBMatrix HumaDutRobDoneOffers HumaDutMatchFtqLogic HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdArmed HumaDutExLoadAgUpdate HumaDutLdOwnerUpdate.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutLdOwnerPins HumaDutStqUpdate
 HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift
 HumaDutLdOwnerRank HumaDutLdOwnerUnique HumaDutNpcDeepLdPosition HumaDutRobDoneTally.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass
 LdOwnerMatrixRead LdOwnerShift LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdIqCard
 HumaDutArbMarks HumaDutStqDataForward HumaDutSqNextWaveCert HumaDutSqNextCert
 HumaDutExLoadAgSelect HumaDutRobDoneSend.

Module NpcDeepLdIqRaised.
Import LdOwnerEnable NpcDeepLdPosition.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Definition gate_true (p:branch*lane):=flag_of st (gate (fst p))=true.
Lemma raised xs k:List.length xs=8%nat ->
 Forall (fun p=>at_pin (gate (fst p)) 1) xs ->
 drives k 1 (VExprUniOp VUniOr (merged_expr xs)) ->
 Exists gate_true xs -> flag_of st k=true.
Proof.
 intros L V D A. destruct xs as [|a [|b [|c [|f [|g [|h [|j [|u [|v tl]]]]]]]]];try discriminate.
 do 8 (inversion V as [|? ? T M];subst;clear V;rename M into V;let n:=fresh "E" in rename T into n).
 pose proof (fun (p:branch*lane) P=>ArbMarks.one d st (ref (gate (fst p))) (flag_of st (gate (fst p))) (StqWrite.flagbit d st H (gate (fst (p:branch*lane))) P)) as one.
 pose proof (fun x y U W=>ArbMarks.pair d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (one x U) (one y W)) as two.
 pose proof (fun x y z w X Y Z W=>ArbMarks.pair d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) (two x y X Y) (two z w Z W)) as four.
 pose proof (ArbMarks.pair d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
  (four a b c f E E0 E1 E2) (four g h j u E3 E4 E5 E6)) as J.
 rewrite (StqDataForward.reduce _ _ H _ _ _ _ J D). rewrite !orb_true_iff.
 repeat rewrite Exists_cons in A. unfold gate_true in A. rewrite Exists_nil in A. tauto.
Qed.
Lemma gate_on q g r c:0<=q<64 -> valid r -> check cache (g,r) c=true ->
 eq_b cache c 1 (expr q r)=true ->
 flag_of st (en r)=true -> grab st (meta r) 14 6=q -> flag_of st (gate g)=true.
Proof.
 intros Q [E [M _]] A B G Z.
 unfold check in A. apply andb_true_iff in A as [_ V].
 assert (X:drives (gate g) 1 (VExprBinOp VBinLAnd (ref (en r)) (ref c))).
 { unfold SqNextWaveCert.eqn in V. rewrite cached in V. unfold drives.
   destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq in V. destruct V as [[-> ->] D]. now rewrite (SqNextCert.sound _ _ D). }
 pose proof (decode _ _ B) as Y.
 pose proof (fragment _ _ H _ 20 14 6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) M) as F.
 
 assert (C:PhysicalGuard.read d st (id c) true).
 { rewrite <- (Z.eqb_refl q). rewrite <- Z at 1. unfold expr in Y. cbv zeta in Y. destruct (q=?0) eqn:J.
   - apply Z.eqb_eq in J. rewrite J in Z |- *. apply (compute _ _ H _ _ _ _ _ _ Y).
     destruct F as [T U]. unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in U. rewrite U. set (x:=grab st (meta r) 14 6) in *. rewrite Z. reflexivity.
   - exact (ExLoadAgSelect.equal _ _ H _ 6 _ _ _ _ Y F (conj Q eq_refl)). }
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ X (StqWrite.flagbit _ _ H _ E) C) as D.
 unfold flag_of. rewrite (ReadRoute.bit_value _ _ _ _ D),G. reflexivity.
Qed.
Theorem push q r:0<=q<64 -> In r LdOwnerPaths.lanes ->
 flag_of st (en r)=true -> grab st (meta r) 14 6=q -> LdOwnerUpdate.allocated st q=true.
Proof.
 intros B R F G. pose proof LdOwnerEnable.verified as V. pose proof NpcDeepLdPosition.checked as A.
 cbv zeta in V,A. rewrite forallb_forall in V,A.
 specialize (V (Z.to_nat q) ltac:(apply in_seq;lia)). specialize (A (Z.to_nat q) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id in V,A by lia.
 pose proof (LdOwnerPaths.verified _ B) as T. unfold verify in T. cbv zeta in T.
 rewrite !andb_true_iff,Nat.eqb_eq in T. destruct T as [[[_ U] L] C].
 refine (raised _ _ L _ (LdOwnerWinner.driver _ _ U) _). 2: {
   pose proof (inputs_checked _ L) as D. rewrite <-D in R.
   assert (W:Forall valid (map snd (path q))) by (rewrite D;exact sources).
   revert V A W R. generalize (path q),(nth (Z.to_nat q) comparisons []).
   induction l as [|[g s] tl IH];intros [|c ct] X Y P Q;try discriminate;try contradiction.
   cbn [all_gates] in X. apply andb_true_iff in X as [J K].
   cbn [addressed] in Y. apply andb_true_iff in Y as [O Z].
   inversion P as [|? ? S0 W];subst.
   destruct Q as [Q|Q].
   + cbn [snd] in Q. subst s. left. exact (gate_on _ _ _ _ B S0 J O F eq_refl).
   + right. exact (IH _ K Z W Q).
 }
 revert C. generalize (path q). induction l as [|[g s] tl IH];[constructor|].
   cbn [audit]. rewrite !andb_true_iff. intros [[X _] Y].
   constructor;[exact (LdOwnerMux.at_gate _ X)|exact (IH Y)].
Qed.
End Run.
End NpcDeepLdIqRaised.
