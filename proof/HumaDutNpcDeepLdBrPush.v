From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerOrigin HumaDutLdOwnerShift
 HumaDutWbRobMask HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch
 HumaDutWbRobEnqueue HumaDutRobDoneDispatch HumaDutNpcDeepLdCut.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass LdOwnerMatrixRead LdOwnerShift.
From Huma Require Import HumaDutRobDoneEnqueue HumaDutNpcDeepLdBrPins HumaDutNpcDeepLdBrRead.
Module NpcDeepLdBrPush.
Import LdOwnerHistory NpcDeepLdBrRead.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma capture q r:0<=q<64 -> winner st q=Some r -> NpcDeepLdCut.packet st q=word st (id (br r)).
Proof.
 intros Q T. unfold NpcDeepLdCut.packet,grab. rewrite (dispatch_word _ _ H _ Q).
 unfold value_of. unfold winner in T. rewrite T.
 unfold entry. rewrite cut_split by lia. rewrite (proj2 (Z.ltb_lt 7 53) ltac:(lia)).
 rewrite cut_split by lia. rewrite Z.ltb_irrefl.
 change (cut (parts (grab st (meta r) 6 14) (word st (id (br r))) 14 32) 0 32=word st (id (br r))).
 rewrite cut_split by lia. rewrite (proj2 (Z.ltb_lt 0 32) ltac:(lia)),cut_zero by lia.
 apply Z.mod_small. exact (proj1 (full d st H _ 32 ltac:(lia)
  (proj1 (proj2 (proj2 (proj1 (Forall_forall _ _) sources _ (origin _ _ _ Q T))))))).
Qed.
Lemma dispatch q r:0<=q<64 -> winner st q=Some r ->
 exists m, RobEnqueue.active st m /\ dispatched st q=LdOwnerOrigin.assigned st m /\
 NpcDeepLdCut.packet st q=StqFastTypeQBOr.code st m.
Proof.
 intros B E. destruct (NpcDeepLdBranches.slot r (origin _ _ _ B E)) as [i [xs [ys [[I [C [L [M V]]]] [U Z0]]]]].
 cbn [fst snd] in I,C,L,M,V. destruct xs as [|x xs];[discriminate|].
 destruct ys as [|y ys];[destruct xs;exact (False_rect _ U)|].
 destruct (LdOwnerMatrixRead.evaluate d st H i x xs lanes I C legal_inputs) as [[_ W] Q].
 assert (N:selected st i lanes<>[]).
 { intro Z. pose proof (LdOwnerWinner.no_fire d st H (map adapter (x::xs)) (en r)
    ltac:(rewrite length_map;exact L) (Q Z) V) as A.
   rewrite (LdOwnerEnable.enabled _ _ _ _ H B E) in A. discriminate. }
 destruct (LdOwnerUnique.unique d st H i I N) as [p S0].
 destruct (LdOwnerUnique.selected_id d st H i p I ltac:(rewrite S0;now left)) as [A [_ J]].
 exists (ordinal p). split;[exact A|].
 pose proof (proj1 (Forall_forall _ _) sources _ (origin _ _ _ B E)) as [_ [P [R _]]].
 split.
 - rewrite (packet_from _ _ H _ _ B E). unfold tag_pair,grab.
   rewrite <- M in W. change (rd d st (id (meta r)) = value 20 (vector st i lanes)) in W.
   rewrite (proj1 (Frame.typed _ _ H _ _ _ _ P)) in W.
   unfold vector in W. rewrite S0 in W. cbn [map fold_right] in W. rewrite Z.lor_0_r in W.
   rewrite <-J. unfold word. now rewrite W.
 - rewrite (capture _ _ B E).
   pose proof (proj2 (evaluate d st H i x xs y ys lanes I C U legal_inputs)) as D.
   rewrite <-Z0 in D. change (rd d st (id (br r))=value 32 (vec st i lanes)) in D.
   rewrite (proj1 (Frame.typed _ _ H _ _ _ _ R)) in D.
   unfold vec in D. rewrite S0 in D. cbn [map fold_right] in D. rewrite Z.lor_0_r in D.
   unfold word. now rewrite D.
Qed.
End Run.
Lemma origin_of init env s t q k n: DutTrace.legal init env s t -> 0<=q<64 ->
 latest s t q=Some k -> LdOwnerRead.index (fst (s t)) q=Z.of_nat n ->
 exists m,WbRobEnqueue.targets (fst (s k)) n m /\
 NpcDeepLdCut.packet (fst (s k)) q=StqFastTypeQBOr.code (fst (s k)) m.
Proof.
 intros L Q W T. destruct (LdOwnerWinner.recent _ _ _ _ _ _ L Q W) as [r [V _]].
 destruct (proj1 (most_recent _ _ _ _) W) as [K _].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H].
 destruct (dispatch _ _ H _ _ Q V) as [m [A [D E]]]. exists m. split;[split;[exact A|]|exact E].
 assert (Y:identity (fst(s t)) q=LdOwnerOrigin.assigned (fst(s k)) m).
 { rewrite (reconstructed _ _ _ _ _ L Q). unfold provenance. now rewrite W. }
 exact (eq_trans (f_equal fst (eq_sym Y)) T).
Qed.
End NpcDeepLdBrPush.
