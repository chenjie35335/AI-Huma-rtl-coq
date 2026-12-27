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
From Huma Require Import HumaDutStqFastTypeQBNowEdge .
From Huma Require Import HumaDutStqFastTypeQBFree HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBGrantPins.
From Huma Require Import HumaDutStqFastTypeQBSlots HumaDutWbRobMask HumaDutRobDoneTally HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBRankPins HumaDutNpcNextCond.
From Huma Require Import HumaDutStqFastTypeQBRank HumaDutStqFastTypeQBFire.
From Huma Require Import HumaDutStqFastTypeQBSelection HumaDutPtwNextOneHot.
From Huma Require Import HumaDutStqFastTypeQBOne HumaDutStqFastTypeQBUnion HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBEncode .
From Huma Require Import HumaDutStqFastTypeQBCodePins .
From Huma Require Import HumaDutStqFastTypeQBCode .
From Huma Require Import HumaDutStqFastTypeQBTagPort HumaDutMatchPath.
Module StqFastTypeQBTagReplay.
Import StqFastTypeQBTagPort StqFastTypeQBCode MatchPipeEdge.
Definition dec st i:=word st (id (dport i)).
Definition dispatched st i:=word st (id (rport i)).
Definition replay (s:nat->IFF) i (o:origin):=match o with Some x=>id_at (fst (s x)) i |None=>0 end.
Lemma decode start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s j) in dec (fst (s (S j))) i =
 if powered (env j) then if take_decode st then id_at st i else dec st i else 0.
Proof.
 intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (pins i I) as (_&_&_&_&B&_&_&_&D&_).
 pose proof (Capture.capture _ _ _ H U _ _ _ D) as F.
 change (word (fst (s (S j))) (id (dport i))=cut (word st 330486) (pos i) 5) in F.
 unfold dec at 1. rewrite F.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [q [G R]]. fold st in G,R.
 pose proof (evaluate q st bus G checked_bus) as E. rewrite width_bus in E.
 rewrite (mask _ _ _ _ _ _ _ _ _ G R bus_eq ltac:(lia) E).
 destruct (powered _).
 - rewrite (extract st bus (pos i) 5 _ _ checked_bus ltac:(unfold pos;lia)
    ltac:(lia) ltac:(rewrite width_bus;unfold pos;lia) B).
   exact (StqFastTypeQBTagPort.decode _ _ _ G I).
 - unfold cut,StqWrite.cut,bitSlice. now rewrite Z.shiftr_0_l,Z.land_0_l.
Qed.
Lemma rename start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s j) in dispatched (fst (s (S j))) i =
 if powered (env j) then if take_rename st then dec st i else dispatched st i else 0.
Proof.
 intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (pins i I) as (_&_&_&_&_&_&_&_&_&D).
 pose proof (Capture.capture _ _ _ H U _ _ _ D) as F.
 change (word (fst (s (S j))) (id (rport i))=cut (word st (in_key i)) 53 5) in F.
 unfold dispatched at 1. rewrite F.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [q [G R]]. fold st in G,R.
 destruct (certified i I) as (_&_&_&_&_&_&_&_&T&B).
 rewrite (mask _ _ _ _ _ _ _ _ _ G R T ltac:(lia) (PhysicalPc.get q st G _ _ _ _ B)).
 destruct (powered _);[exact (StqFastTypeQBTagPort.rename _ _ _ G I)|reflexivity].
Qed.
Lemma pipeline start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 dec (fst (s (S j))) i=replay s i (decode_time env s (S j)) /\
 dispatched (fst (s (S j))) i=replay s i (rename_time env s (S j)).
Proof.
 intros L I. induction j as [|j IH];rewrite (decode _ _ _ _ _ L I),(rename _ _ _ _ _ L I).
 - cbn [decode_time rename_time]. rewrite (begin_reset _ _ _ _ L). split;reflexivity.
 - destruct (IH (DutEdge.previous _ _ _ _ L)) as [D R].
   rewrite D,R. cbn [decode_time rename_time]. unfold at_cycle.
   destruct (powered (env (S j))), (take_decode (fst (s (S j)))), (take_rename (fst (s (S j))));split;reflexivity.
Qed.
Theorem assigned start env s a i r k : DutTrace.legal start env s a -> (i<8)%nat ->
 rename_time env s a=Some r -> 0<k<32 ->
 (StqFastTypeQBPrefix.tag (fst (s r)) i k=true <-> dispatched (fst (s a)) i=k).
Proof.
 intros L I R K. destruct a;[discriminate R|].
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ R) as T.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ r L ltac:(lia))) as [d H].
 rewrite (proj2 (pipeline _ _ _ _ _ L I)),R. exact (identifies H i k I K).
Qed.
End StqFastTypeQBTagReplay.
