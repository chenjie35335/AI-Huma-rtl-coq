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
From Huma Require Import HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBValid.
From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBLaneDrop HumaDutStqFastTypeQBFireRoute HumaDutReadRoute HumaDutRobDoneBase.
Module StqFastTypeQBPipeDecode.
Import StqFastTypeQBPack ExLoadBits StqFastTypeQBValid StqFastTypeQBAlive StqFastTypeQBLaneDrop StqFastTypeQBFireRoute.
Lemma advance start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s j) in powered (env j)=true -> flag st 89879=false -> flag st 236994=false ->
 valid (fst (s (S j))) i = if take_decode st then lane st i else valid st i && negb (sent st i).
Proof.
 intros L I st P R0 M0. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (F:Capture.ff 8 (Tap 256533 8 None 863 451) (Tap 330487 8 None 649 155)) by
  (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ H U _ _ _ F) as Y.
 change (word (fst (s (S j))) 256533=word st 330487) in Y.
 unfold valid. rewrite Y.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (reset _ _ _ _ J) as [f [B R]]. fold st in B,R.
 rewrite (MatchDecodeBus.mask f st 330487 649 155 8 (node 330490) _ _ B R ltac:(vm_compute;reflexivity)
   ltac:(lia) (PhysicalPc.get f st B 330490 8 648 44 ltac:(vm_compute;auto))).
 rewrite P.
 destruct (DutInput.at_edge _ _ _ _ J) as [g [D [M K]]].
 assert (E:row_at inputs 8 1199=Some (RV.Eqn 381795 8 false None (RV.resize 8 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 destruct (K _ _ _ E) as [x [_ W]]. rewrite (route g st x i D (eq_trans (M _ _ _ E) W) I).

 fold st in D. rewrite R0,M0. unfold no_change. rewrite (retain D i I). reflexivity.
Qed.
Lemma ready d st i : observed d st -> (i<8)%nat ->
 take_decode st=true -> valid st i=true -> sent st i=true.
Proof.
 intros H I A B.
 pose proof (gate_and d st H 177205 535 304 177190 177199 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 177190 532 41 ltac:(vm_compute;auto)) (tap_bit _ _ H 177199 288 210 ltac:(vm_compute;auto))) as G.
 pose proof (gate_and d st H 177216 538 121 177205 177213 _ _ ltac:(vm_compute;reflexivity)
   G (tap_bit _ _ H 177213 3 666 ltac:(vm_compute;auto))) as F.
 unfold take_decode in A. rewrite (ReadRoute.bit_value _ _ _ _ F),!andb_true_iff in A.
 pose proof (PhysicalPc.get d st H 177182 8 527 204 ltac:(vm_compute;auto)) as X.
 assert (Y:Done.implies_full d st 8 (node 177182) (word st 177182=2^8-1)) by
   (exists (word st 177182);split;[exact X|auto]).
 destruct (Done.reduce _ _ H 532 41 177190 _ _ Y ltac:(vm_compute;reflexivity)) as [b [U V]].
 rewrite (ReadRoute.bit_value _ _ _ _ U) in A. specialize (V (proj1 (proj1 A))).
 pose proof (relay d st (ReadZero.L 177172 15 81) 8 (invert (RV.resize 8 (node 256533))) _
  H ltac:(lia) ltac:(vm_compute;reflexivity)
  (ExLoadBits.inverted _ _ _ _ _ (sized d st 8 _ _ ltac:(lia)
     (from_good d st 8 (node 256533) _ (PhysicalPc.get d st H 256533 8 863 451 ltac:(vm_compute;auto)))))) as Z.
 pose proof (drive d st H (ReadZero.L 177182 527 204) 8 (either sent_bus (node 177172)) _ ltac:(lia)
   ltac:(vm_compute;reflexivity) (disjunction _ _ _ _ _ _ _ (dispatch_bits H) Z)
   (Z.of_nat i) ltac:(lia)) as C.
 change (Z.testbit (word st 177182) (Z.of_nat i)=sent st (Z.to_nat (Z.of_nat i)) || negb (valid st i)) in C.
 rewrite V,Nat2Z.id,B,orb_false_r in C. rewrite <-C. change (Z.testbit (Z.ones 8) (Z.of_nat i)=true). apply Z.ones_spec_low;lia.
Qed.
End StqFastTypeQBPipeDecode.
