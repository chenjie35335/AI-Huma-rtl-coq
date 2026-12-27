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
Module StqFastTypeQBAlive.
Import StqFastTypeQBPack ExLoadBits StqFastTypeQBValid.
Definition no_change st i:=valid st i && Z.testbit (word st 167821) (Z.of_nat i).
Lemma route d st x i : observed d st -> rd d st 381795=value 8 x -> (i<8)%nat ->
 Z.testbit (word st 330490) (Z.of_nat i) =
 if flag st 89879 || flag st 236994 then false else
 if take_decode st then lane st i else no_change st i.
Proof.
 intros H X I.
 pose proof (drive d st H (ReadZero.L 167828 532 7) 8 (both (node 256533) (node 167821)) _ ltac:(lia)
  ltac:(vm_compute;reflexivity)
  (conjunction d st 8 _ _ _ _
   (from_good d st 8 (node 256533) _ (PhysicalPc.get d st H 256533 8 863 451 ltac:(vm_compute;auto)))
   (from_good d st 8 (node 167821) _ (PhysicalPc.get d st H 167821 8 527 201 ltac:(vm_compute;auto)))) (Z.of_nat i) ltac:(lia)) as A.
 change (Z.testbit (word st 167828) (Z.of_nat i)=no_change st i) in A.
 pose proof (relay d st (ReadZero.L 330488 642 666) 8 (VExprCond (node 177216) group (node 167828)) _
  H ltac:(lia) ltac:(vm_compute;reflexivity)
  (mux _ _ _ _ _ _ _ _ _ (tap_bit d st H 177216 538 121 ltac:(vm_compute;auto)) (pack H)
   (from_good d st 8 (node 167828) _ (PhysicalPc.get d st H 167828 8 532 7 ltac:(vm_compute;auto))))) as B.
 pose proof (LoadLogic.gate_or d st H 167862 288 207 89879 236994 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto))
  (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto))) as G.
 assert (U:models d st 8 (node 381795) (test x)) by (exists x;split;[exact X|reflexivity]).
 pose proof (relay d st (ReadZero.L 330489 643 585) 8 (VExprCond (node 167862) (node 381795) (node 330488)) _
  H ltac:(lia) ltac:(vm_compute;reflexivity) (mux _ _ _ _ _ _ _ _ _ G U B)) as C.
 assert (Z0:models d st 8 (RV.lit 8 0) (test 0)) by (exists 0;split;reflexivity).
 pose proof (drive d st H (ReadZero.L 330490 648 44) 8 (VExprCond (node 167862) (RV.lit 8 0) (node 330489)) _
  ltac:(lia) ltac:(vm_compute;reflexivity) (mux _ _ _ _ _ _ _ _ _ G Z0 C) (Z.of_nat i) ltac:(lia)) as P.
 unfold take_decode. destruct (flag st 89879 || flag st 236994).
 - exact (eq_trans P (Z.bits_0 _)).
 - destruct (flag st 177216);[rewrite <- (Nat2Z.id i) at 2;exact P|exact (eq_trans P A)].
Qed.
Lemma prior start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 valid (fst (s (S j))) i=true ->
 let st:=fst (s j) in
 powered (env j)=true /\ flag st 89879=false /\ flag st 236994=false /\
 (if take_decode st then lane st i else valid st i)=true.
Proof.
 intros L I V st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (F:Capture.ff 8 (Tap 256533 8 None 863 451) (Tap 330487 8 None 649 155)) by
  (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ H U _ _ _ F) as Y.
 change (word (fst (s (S j))) 256533=word st 330487) in Y.
 unfold valid in V. rewrite Y in V.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (reset _ _ _ _ J) as [f [B R]]. fold st in B,R.
 rewrite (MatchDecodeBus.mask f st 330487 649 155 8 (node 330490) _ _ B R ltac:(vm_compute;reflexivity)
   ltac:(lia) (PhysicalPc.get f st B 330490 8 648 44 ltac:(vm_compute;auto))) in V.
 destruct (powered _);[|rewrite Z.bits_0 in V;discriminate].
 destruct (DutInput.at_edge _ _ _ _ J) as [g [D [M K]]].
 assert (E:row_at inputs 8 1199=Some (RV.Eqn 381795 8 false None (RV.resize 8 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 destruct (K _ _ _ E) as [x [_ W]]. rewrite (route g st x i D (eq_trans (M _ _ _ E) W) I) in V.
 clear -V. destruct (flag st 89879),(flag st 236994);[discriminate V|discriminate V|discriminate V|].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. destruct (take_decode st);[exact V|exact (proj1 (proj1 (andb_true_iff _ _) V))].
Qed.
End StqFastTypeQBAlive.
