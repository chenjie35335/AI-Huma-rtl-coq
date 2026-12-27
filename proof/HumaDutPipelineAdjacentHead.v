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
From Huma Require Import HumaDutRobDoneCursor HumaDutRobDoneSpan HumaDutRobDoneAdvance
 HumaDutWbBase HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutRobDoneHead HumaDutRobDoneStep HumaDutRobDoneOccupancy.
Module PipelineAdjacentHead.
Import RobCursor RobAdvance.
Lemma high d st : observed d st -> flag st 89879=false ->
 word st 295627=bitSlice (total st (RobSpan.count st)) 7 8.
Proof.
 intros H F. destruct (chain _ _ H) as [_ A].
 pose proof (WbBase.observed_pin d st 295631 8 _ A) as R.
 pose proof (good_tap d st H 1 (Tap 295631 8 (Some 7) 339 317) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as V.
 pose proof (mux d st H 295627 343 153 1 89879 (RV.lit 1 0)
    (tap_expr 1 (Tap 295631 8 (Some 7) 339 317)) _ 0 _ ltac:(vm_compute;reflexivity)
    ltac:(lia) (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) V) as M.
 pose proof (WbBase.observed_pin d st 295627 1 _ (proj2 M)) as N.
 rewrite F in N. unfold word at 1. rewrite N.
 change (bitSlice (word st 295631) 7 8=bitSlice (total st (RobSpan.count st)) 7 8).
 unfold word at 1. now rewrite R.
Qed.
Lemma latch d st:observed d st -> PhysicalGuard.read d st 2 true -> word st 295611=word st 295627.
Proof.
 intros H X.
 pose proof (good_tap d st H 1 (Tap 295627 1 None 343 153) ltac:(lia)
    ltac:(vm_compute;auto)) as [B V].
 unfold word at 1. rewrite <- (proj1 (typed _ _ H 346 76 295611 1 ltac:(vm_compute;auto))).
 rewrite (RobHead.g d st H 295611 346 76 1 (node 295627) 0 true _
    ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) B V). reflexivity.
Qed.
Lemma join_tag x : 0<=x<256 -> bitSlice x 7 8 *128 + bitSlice x 0 7=x.
Proof.
 intro B. rewrite !bitSlice_alt by lia. unfold bitSlice'.
 change (x/128 mod 2*128+x/1 mod 128=x). rewrite Z.div_1_r.
 rewrite Z.mod_small by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
 pose proof (Z.div_mod x 128 ltac:(lia)). lia.
Qed.
Theorem move init env s j : DutTrace.legal init env s (S j) ->
 DutTrace.signal (env j) reset_n_id 1 1 -> flag (fst(s j)) 89879=false ->
 ext (fst(s(S j)))=(ext (fst(s j))+RobOccupancy.used (fst(s j))) mod 256.
Proof.
 intros L R F. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d' [H' [A D]]].
 pose proof (proj1 (RobHeadStep.on_trace _ _ _ _ true L R)) as M.
 unfold RobHeadStep.update in M. rewrite F,<-RobHeadStep.moved_low in M.
 unfold ext at 1. rewrite M.
 rewrite (RobCursor.capture d _ _ 260316 1 295611 865 1257 346 76 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
 rewrite (latch d' _ H' (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))), (high d _ H F).
 apply join_tag. unfold total. apply Z.mod_pos_bound;lia.
Qed.
End PipelineAdjacentHead.
