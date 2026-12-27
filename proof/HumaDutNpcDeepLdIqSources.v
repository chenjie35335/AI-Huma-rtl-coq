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
Module NpcDeepLdIqSources.
Lemma wires p:In p lanes ->
 id (slot (snd p))=NpcDeepLdIqTree.ldq (ordinal p).
Proof.
 intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];reflexivity.
Qed.
Lemma position st p:In p lanes -> cut (code st (snd p)) 14 6=NpcDeepLdIqOrigin.addr st (ordinal p).
Proof.
 intros I. unfold code. rewrite (wires _ I). rewrite cut_split by lia.
 rewrite (proj2 (Z.ltb_ge 14 7) ltac:(lia)). rewrite cut_split by lia.
 rewrite (proj2 (Z.ltb_ge (14-7) 7) ltac:(lia)). reflexivity.
Qed.
Lemma incoming i:(i<8)%nat ->
 drives (LdOwnerRank.source i) 1 (VExprBinOp VBinLAnd (RobTally.raw i) (ref (NpcDeepLdIqRequest.fire i))).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma issued i:(i<8)%nat -> LdOwnerRank.req st i=true -> flag_of st (NpcDeepLdIqRequest.fire i)=true.
Proof.
 intro I. pose proof (RobTally.offered _ _ H _ I) as C.
 pose proof (flagbit d st H _ (proj1 (proj2 (NpcDeepLdIqRequest.ports _ I)))) as G.
 pose proof (LdOwnerClass.both _ _ H _ _ _ _ _ (incoming _ I) C G) as E.
 unfold LdOwnerRank.req,flag_of. rewrite (ReadRoute.bit_value _ _ _ _ E). intros X.
 exact (proj2 (andb_prop _ _ X)).
Qed.
Lemma allocated q:0<=q<64 -> LdOwnerUpdate.allocated st q=true ->
 exists m,fired st m /\ NpcDeepLdIqOrigin.addr st m=q /\ dispatched st q=LdOwnerOrigin.assigned st m.
Proof.
 intros B F. destruct (LdOwnerWinner.won _ _ H _ B F) as [r [E [G Y]]].
 destruct (LdOwnerOrigin.slot r G) as [i [xs [I [C [Z0 [M V]]]]]].
 cbn [fst snd] in I,C,Z0,M,V. destruct xs as [|x xs];[discriminate|].
 destruct (LdOwnerMatrixRead.evaluate d st H i x xs lanes I C legal_inputs) as [[_ D] Q].
 assert (N:selected st i lanes<>[]).
 { intro Z. pose proof (LdOwnerWinner.no_fire d st H (map adapter (x::xs)) (en r)
    ltac:(rewrite length_map;exact Z0) (Q Z) V) as A.
   rewrite (LdOwnerEnable.enabled _ _ _ _ H B E) in A. discriminate. }
 destruct (LdOwnerUnique.unique d st H i I N) as [p S0].
 assert (In p (selected st i lanes)) as P by (rewrite S0;now left).
 destruct (LdOwnerUnique.selected_id d st H i p I P) as [A [_ J]].
 pose proof (proj1 (LdOwnerUnique.at_rank d st H i p I P)) as T.
 exists (ordinal p). split;[exact (conj A (issued _ (proj1 A) T))|].
 pose proof (proj1 (Forall_forall _ _) sources _ G) as [_ [R _]].
 rewrite <-M in D. change (rd d st (id (meta r)) = value 20 (vector st i lanes)) in D.
 rewrite (proj1 (Frame.typed _ _ H _ _ _ _ R)) in D.
 unfold vector in D. rewrite S0 in D. cbn [map fold_right] in D. rewrite Z.lor_0_r in D.
 assert (U:word st (id (meta r))=code st (snd p)) by (unfold word at 1;now rewrite D).
 split.
 - rewrite <- (position st p ltac:(apply filter_In in P;tauto)),<-U.
   exact (NpcDeepLdPosition.slot _ _ H _ _ B E).
 - unfold tag_pair,grab in Y. rewrite U in Y. exact (eq_trans Y J).
Qed.
End Run.
End NpcDeepLdIqSources.
