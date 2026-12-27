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
Module StqFastTypeQBNowEdge.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBNow.
Definition update st k :=
 let old:=now st k && negb (active k && StqFastTypeQBClear.cleared st k) in
 if flag st 89879 then false else
 if flag st 236994 then old && negb (active k && (now st k && negb (checkpoint st k)))
 else old || committed st k.
Lemma route d st x k : observed d st -> rd d st 381833=value 32 x -> 0<=k<32 ->
 Z.testbit (word st 330692) k = update st k.
Proof.
 intros H X K. pose proof (live H) as V.
 pose proof (relay d st (ReadZero.L 159156 277 197) 32 (both (node 159151) (node 159155)) _
  H ltac:(lia) ltac:(vm_compute;reflexivity) (conjunction _ _ _ _ _ _ _ V (retained H))) as Y.
 pose proof (relay d st (ReadZero.L 159161 756 263) 32 (either (node 159151) (node 158838)) _
  H ltac:(lia) ltac:(vm_compute;reflexivity) (disjunction _ _ _ _ _ _ _ V
  (from_good d st 32 (node 158838) _ (PhysicalPc.get d st H 158838 32 754 41 ltac:(vm_compute;auto))))) as N.
 pose proof (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto)) as G.
 pose proof (relay d st (ReadZero.L 330688 763 170) 32
  (VExprCond (node 236994) (node 159156) (node 159161)) _ H ltac:(lia) ltac:(vm_compute;reflexivity)
  (mux _ _ _ _ _ _ _ _ _ (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto)) Y N)) as D.
 assert (U:models d st 32 (node 381833) (test x)) by (exists x;split;[exact X|reflexivity]).
 pose proof (relay d st (ReadZero.L 330689 765 187) 32 (VExprCond (node 89879) (node 381833) (node 330688)) _
  H ltac:(lia) ltac:(vm_compute;reflexivity) (mux _ _ _ _ _ _ _ _ _ G U D)) as C.
 assert (Z0:models d st 32 (RV.lit 32 0) (test 0)) by (exists 0;split;reflexivity).
 pose proof (drive d st H (ReadZero.L 330692 765 815) 32 (VExprCond (node 89879) (RV.lit 32 0) (node 330689)) _
  ltac:(lia) ltac:(vm_compute;reflexivity) (mux _ _ _ _ _ _ _ _ _ G Z0 C) k K) as P.
 unfold update. destruct (flag st 89879);[exact (eq_trans P (Z.bits_0 _))|].
 destruct (flag st 236994);exact P.
Qed.
Theorem edge start env s j k : DutTrace.legal start env s (S j) -> 0<=k<32 ->
 now (fst (s (S j))) k = if powered (env j) then update (fst (s j)) k else false.
Proof.
 intros L K. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (F:Capture.ff 32 (Tap 236997 32 None 849 1025) (Tap 330685 32 None 766 589)) by
  (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ H U _ _ _ F) as Y.
 set (st:=fst (s j)).
 change (word (fst (s (S j))) 236997=word st 330685) in Y.
 unfold now. rewrite Y.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (reset _ _ _ _ J) as [f [B R]]. fold st in B,R.
 rewrite (MatchDecodeBus.mask f st 330685 766 589 32 (node 330692) _ _ B R ltac:(vm_compute;reflexivity)
   ltac:(lia) (PhysicalPc.get f st B 330692 32 765 815 ltac:(vm_compute;auto))).
 destruct (powered _);[|apply Z.bits_0].
 destruct (DutInput.at_edge _ _ _ _ J) as [g [D [M Q]]].
 assert (E:row_at inputs 8 1237=Some (RV.Eqn 381833 32 false None (RV.resize 32 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 destruct (Q _ _ _ E) as [x [_ W]]. exact (route g st x k D (eq_trans (M _ _ _ E) W) K).
Qed.
End StqFastTypeQBNowEdge.
