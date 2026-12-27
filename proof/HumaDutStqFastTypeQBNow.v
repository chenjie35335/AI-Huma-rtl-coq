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
Module StqFastTypeQBNow.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix.
Definition committed st k:=Z.testbit (word st 158838) k.
Definition checkpoint st k:=Z.testbit (word st 165873) k.
Definition zero_low x:=join 32 1 (tap_expr 31 (Tap x 32 (Some 1) 0 0)) (RV.lit 1 0).
Definition active k:=(0<?k).
Section Logic.
Context {d st} (H:observed d st).
Lemma trim x p n : located p n x 32 ->
 models d st 32 (zero_low x) (fun k=>active k && Z.testbit (word st x) k).
Proof.
 intro T. assert (P:proper 31 (Tap x 32 (Some 1) p n)) by (split;[exact T|cbn;lia]).
 pose proof (proj2 (good_tap _ _ H 31 _ ltac:(lia) P)) as E.
 exists (parts (bitSlice (word st x) 1 32) 0 31 1).
 split.
 - exact (LoadLogic.join_value d st 31 1 _ (RV.lit 1 0) _ 0 ltac:(lia) ltac:(lia) E eq_refl).
 - intros k K. unfold parts,active. rewrite Z.mod_0_l,Z.lor_0_r by lia.
   destruct (0<?k) eqn:A.
   + apply Z.ltb_lt in A. rewrite Z.shiftl_spec_high,Z.mod_pow2_bits_low by lia.
     rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite <-Z.shiftr_div_pow2 by lia.
     rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia. replace (k-1+1) with k by lia. reflexivity.
   + apply Z.ltb_ge in A. rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
Lemma live :
 models d st 32 (node 159151)
  (fun k=>now st k && negb (active k && StqFastTypeQBClear.cleared st k)).
Proof.
 pose proof (relay d st (ReadZero.L 165459 5 886) 32 (invert (RV.resize 32 (zero_low 236992))) _ H
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (ExLoadBits.inverted _ _ _ _ _ (sized d st 32 _ _ ltac:(lia) (trim 236992 849 1020 ltac:(vm_compute;auto))))) as G.
 exact (relay d st (ReadZero.L 159151 23 879) 32 (both (node 236997) (node 165459)) _ H
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (conjunction d st 32 _ _ _ _
   (from_good d st 32 (node 236997) _ (PhysicalPc.get d st H 236997 32 849 1025 ltac:(vm_compute;auto))) G)).
Qed.
Lemma retained :
 models d st 32 (node 159155)
  (fun k=>negb (active k && (now st k && negb (checkpoint st k)))).
Proof.
 pose proof (relay d st (ReadZero.L 159108 269 19) 32 (invert (RV.resize 32 (node 165873))) _ H
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (ExLoadBits.inverted _ _ _ _ _ (sized d st 32 _ _ ltac:(lia) (from_good d st 32 (node 165873) _
   (PhysicalPc.get d st H 165873 32 268 217 ltac:(vm_compute;auto)))))) as G.
 pose proof (drive d st H (ReadZero.L 159117 269 700) 32 (both (node 236997) (node 159108)) _
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (conjunction d st 32 _ _ _ _
   (from_good d st 32 (node 236997) _ (PhysicalPc.get d st H 236997 32 849 1025 ltac:(vm_compute;auto))) G)) as Q.
 pose proof (trim 159117 269 700 ltac:(vm_compute;auto)) as [x [T B]].
 refine (relay d st (ReadZero.L 159155 271 11) 32 (invert (RV.resize 32 (zero_low 159117))) _ H
  ltac:(lia) ltac:(vm_compute;reflexivity)
  (ExLoadBits.inverted d st 32 _ _ (sized d st 32 _ _ ltac:(lia) _))).
 exists x. split;[assumption|]. intros k K.
 rewrite B by lia. f_equal. exact (Q k K).
Qed.
End Logic.
End StqFastTypeQBNow.
