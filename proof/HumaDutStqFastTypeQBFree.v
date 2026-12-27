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
Module StqFastTypeQBFree.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBNow.
Definition free st k:=Z.testbit (word st 236998) k.
Definition empty_tags k:=Z.testbit 4294967294 k.
Definition update st k :=
 let old:=free st k || (active k && StqFastTypeQBClear.cleared st k) in
 if flag st 89879 then empty_tags k else
 if flag st 236994 then old || (active k && (now st k && negb (checkpoint st k)))
 else old && negb (committed st k).
Section Logic.
Context {d st} (H:observed d st).
Lemma recovered : models d st 32 (zero_low 159117)
  (fun k=>active k && (now st k && negb (checkpoint st k))).
Proof.
 pose proof (relay d st (ReadZero.L 159108 269 19) 32 (invert (RV.resize 32 (node 165873))) _ H
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (ExLoadBits.inverted _ _ _ _ _ (sized d st 32 _ _ ltac:(lia) (from_good d st 32 (node 165873) _
   (PhysicalPc.get d st H 165873 32 268 217 ltac:(vm_compute;auto)))))) as G.
 pose proof (drive d st H (ReadZero.L 159117 269 700) 32 (both (node 236997) (node 159108)) _
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (conjunction d st 32 _ _ _ _
   (from_good d st 32 (node 236997) _ (PhysicalPc.get d st H 236997 32 849 1025 ltac:(vm_compute;auto))) G)) as Q.
 pose proof (trim H 159117 269 700 ltac:(vm_compute;auto)) as [x [T B]].
 exists x. split;[assumption|]. intros k K. rewrite B by lia. f_equal. exact (Q k K).
Qed.
Lemma available :
 models d st 32 (node 159133)
  (fun k=>free st k || (active k && StqFastTypeQBClear.cleared st k)).
Proof.
 exact (relay d st (ReadZero.L 159133 13 1036) 32 (either (node 236998) (zero_low 236992)) _ H
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (disjunction d st 32 _ _ _ _
   (from_good d st 32 (node 236998) _ (PhysicalPc.get d st H 236998 32 849 1026 ltac:(vm_compute;auto)))
   (trim H 236992 849 1020 ltac:(vm_compute;auto)))).
Qed.
Lemma removed : models d st 32 (node 159157) (fun k=>negb (committed st k)).
Proof.
 exact (relay d st (ReadZero.L 159157 756 262) 32 (invert (RV.resize 32 (node 158838))) _ H
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (ExLoadBits.inverted _ _ _ _ _ (sized d st 32 _ _ ltac:(lia) (from_good d st 32 (node 158838) _
   (PhysicalPc.get d st H 158838 32 754 41 ltac:(vm_compute;auto)))))).
Qed.
End Logic.
Lemma route d st x k : observed d st -> rd d st 381834=value 32 x -> 0<=k<32 ->
 Z.testbit (word st 330693) k = update st k.
Proof.
 intros H X K. pose proof (available H) as V.
 pose proof (relay d st (ReadZero.L 159152 271 10) 32 (either (node 159133) (zero_low 159117)) _
  H ltac:(lia) ltac:(vm_compute;reflexivity) (disjunction _ _ _ _ _ _ _ V (recovered H))) as Y.
 pose proof (relay d st (ReadZero.L 159158 763 169) 32 (both (node 159133) (node 159157)) _
  H ltac:(lia) ltac:(vm_compute;reflexivity) (conjunction _ _ _ _ _ _ _ V (removed H))) as N.
 pose proof (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto)) as G.
 pose proof (relay d st (ReadZero.L 330690 765 186) 32
  (VExprCond (node 236994) (node 159152) (node 159158)) _ H ltac:(lia) ltac:(vm_compute;reflexivity)
  (mux _ _ _ _ _ _ _ _ _ (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto)) Y N)) as D.
 assert (U:models d st 32 (node 381834) (test x)) by (exists x;split;[exact X|reflexivity]).
 pose proof (relay d st (ReadZero.L 330691 765 814) 32 (VExprCond (node 89879) (node 381834) (node 330690)) _
  H ltac:(lia) ltac:(vm_compute;reflexivity) (mux _ _ _ _ _ _ _ _ _ G U D)) as C.
 assert (Z0:models d st 32 (RV.lit 32 4294967294) (test 4294967294)) by (exists 4294967294;split;reflexivity).
 pose proof (drive d st H (ReadZero.L 330693 766 588) 32 (VExprCond (node 89879) (RV.lit 32 4294967294) (node 330691)) _
  ltac:(lia) ltac:(vm_compute;reflexivity) (mux _ _ _ _ _ _ _ _ _ G Z0 C) k K) as P.
 unfold update. destruct (flag st 89879);[exact P|].
 destruct (flag st 236994);exact P.
Qed.
Theorem edge start env s j k : DutTrace.legal start env s (S j) -> 0<=k<32 ->
 free (fst (s (S j))) k = if powered (env j) then update (fst (s j)) k else empty_tags k.
Proof.
 intros L K. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (F:Capture.ff 32 (Tap 236998 32 None 849 1026) (Tap 330686 32 None 767 859)) by
  (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ H U _ _ _ F) as Y.
 set (st:=fst (s j)).
 change (word (fst (s (S j))) 236998=word st 330686) in Y.
 unfold free. rewrite Y.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (reset _ _ _ _ J) as [f [B R]]. fold st in B,R.
 pose proof (LoadLogic.mux f st B 330686 767 859 32 2 (node 330693) (RV.lit 32 4294967294) _ _ 4294967294
  ltac:(vm_compute;reflexivity) ltac:(lia) R (PhysicalPc.get f st B 330693 32 766 588 ltac:(vm_compute;auto))
   (conj (A:=0<=4294967294<2^32) ltac:(lia) eq_refl)) as Z0.
 rewrite (MatchFtqBus.same _ _ _ _ _ Z0).
 destruct (powered _);[|reflexivity].
 destruct (DutInput.at_edge _ _ _ _ J) as [g [D [M Q]]].
 assert (E:row_at inputs 8 1238=Some (RV.Eqn 381834 32 false None (RV.resize 32 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 destruct (Q _ _ _ E) as [x [_ W]]. exact (route g st x k D (eq_trans (M _ _ _ E) W) K).
Qed.
End StqFastTypeQBFree.
