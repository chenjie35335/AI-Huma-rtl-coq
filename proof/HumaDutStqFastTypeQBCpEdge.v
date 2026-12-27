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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQCutTag HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBCpRead HumaDutStqFastTypeQBUnion.
From Huma Require Import HumaDutStqFastTypeQBCpPins HumaDutCapture.
From Huma Require Import HumaDutStqFastTypeQBCpLatch HumaDutStqFastTypeQBCpWrite HumaDutNpcDeepBackLeast.
From Huma Require Import HumaDutStqFastTypeQBCpEnable HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBClear.
Module StqFastTypeQBCpEdge.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBCpRead StqFastTypeQBCpPins StqFastTypeQBCpLatch StqFastTypeQBCpWrite StqFastTypeQBCpEnable.
Definition retain st j k:=saved st j k && negb ((0<?k) && StqFastTypeQBClear.cleared st k).
Lemma transition start env s t j k : DutTrace.legal start env s (S t) -> powered (env t)=true ->
 (j<31)%nat -> 0<=k<32 -> let st:=fst (s t) in exists b:bool,
 (b=true <-> active st j) /\
 saved (fst (s (S t))) j k=if b then accum st j 7 k else retain st j k.
Proof.
 intros L P J K st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ (flip _ J)) as Y.
 change (word (fst (s (S t))) (id (bank j))=word st (id (linkreg j))) in Y.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [f [B R]]. fold st in B,R.
 destruct (pins _ J) as (_&A&C&D).
 unfold saved at 1. rewrite Y,(MatchDecodeBus.mask f st _ _ _ 32 _ _ _ B R D ltac:(lia)
  (PhysicalPc.get _ _ B _ _ _ _ (ReadZero.width_of _ _ _ C))),P.
 pose proof (relay f st (ReadZero.L 165459 5 886) 32 (invert (RV.resize 32 (StqFastTypeQBNow.zero_low 236992))) _ B
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (ExLoadBits.inverted _ _ _ _ _ (sized f st 32 _ _ ltac:(lia)
   (StqFastTypeQBNow.trim B 236992 849 1020 ltac:(vm_compute;auto))))) as G.
 assert (V:models f st 32 (op (hold j)) (retain st j)).
 { exact (relay f st _ 32 _ _ B ltac:(lia) A (conjunction f st 32 _ _ _ _
   (from_good f st 32 (op (bank j)) _ (PhysicalPc.get _ _ B _ _ _ _ (proj1 (StqFastTypeQBCpRead.pins _ J)))) G)). }
 destruct (route B _ J) as [b [F T]]. exists b. split;[exact T|].
 pose proof (drive f st B _ 32 _ _ ltac:(lia) C (mux f st 32 _ _ _ _ _ _ F (combined B _ J 7 ltac:(lia)) V) k K) as E.
 destruct b;exact E.
Qed.
Lemma write start env s t j k i : DutTrace.legal start env s (S t) -> powered (env t)=true ->
 (j<31)%nat -> 0<=k<32 -> (i<8)%nat ->
 StqFastTypeQBOrigin.accepted (fst (s t)) i -> StqFastTypeQBPrefix.tag (fst (s t)) i (Z.of_nat (S j))=true ->
 (StqFastTypeQBPrefix.mask_before (fst (s t)) i k || StqFastTypeQBPrefix.tag (fst (s t)) i k)=true -> saved (fst (s (S t))) j k=true.
Proof.
 intros L P J K I A T W. destruct (contribute _ _ _ _ I A T W) as [X Y].
 destruct (transition _ _ _ _ _ _ L P J K) as [b [R D]].
 rewrite D,(proj2 R (ex_intro _ i (conj I X))). exact Y.
Qed.
Lemma keep start env s t j k : DutTrace.legal start env s (S t) -> powered (env t)=true ->
 (j<31)%nat -> 0<=k<32 -> StqFastTypeQBClear.cleared (fst (s t)) k=false ->
 (forall i,(i<8)%nat -> StqFastTypeQBPrefix.tag (fst (s t)) i (Z.of_nat (S j))=false) ->
 saved (fst (s t)) j k=true -> saved (fst (s (S t))) j k=true.
Proof.
 intros L P J K V G S0. destruct (transition _ _ _ _ _ _ L P J K) as [b [R D]].
 destruct b.
 - destruct (proj1 R eq_refl) as [i [I C]]. unfold choose in C. rewrite (G _ I) in C. discriminate.
 - rewrite D. unfold retain. rewrite S0,V,andb_false_r;reflexivity.
Qed.
End StqFastTypeQBCpEdge.
