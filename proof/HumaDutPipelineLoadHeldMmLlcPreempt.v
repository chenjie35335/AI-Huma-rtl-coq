From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutMatchFtqLogic HumaDutStore.
Import NativeStore MatchFtqBus.
From Huma Require Import HumaDutLoadAddress HumaDutStqWrite HumaDutCapture.
Import StqWrite.
From Huma Require Import HumaDutMatchExtract HumaDutPipelineLoadMerge HumaDutPipelineLoadHeldMmLlcSlots
 HumaDutPipelineLoadHeldMmLlcShift HumaDutPipelineLoadHeldMmLlcHeld.
Module PipelineLoadHeldMmLlcPreempt.
Import PipelineLoadHeldMmLlcSlots.
Definition data:=tap_expr 45 (Tap 194537 625 (Some 576) 448 210).
Definition one:=join 46 45 (RV.lit 1 1) data.
Definition two:=join 92 46 one one.
Definition copies:=join 184 92 two two.
Definition active:=VExprBinOp VBinBAnd (node 194565) copies.
Definition passive:=VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 194565)) slots.
Definition merge:=VExprBinOp VBinBOr active passive.
Lemma part x y:cut (Z.land x y) 1 4=Z.land (cut x 1 4) (cut y 1 4).
Proof.
 unfold cut,bitSlice. rewrite Z.shiftr_land. apply Z.bits_inj. intro j. rewrite !Z.land_spec.
 destruct (Z.testbit _ j), (Z.testbit _ j), (Z.testbit _ j);reflexivity.
Qed.
Lemma packet d st (H:observed d st):exists x,good d st 184 copies x /\
 cut x 1 4=cut (word st 194537) 577 4.
Proof.
 assert (T:Bus.proper 45 (Tap 194537 625 (Some 576) 448 210)) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 45 _ ltac:(lia) T) as G.
 change (good d st 45 data (bitSlice (word st 194537) 576 (576+45))) in G.
 pose proof (LoadAddress.combine d st 1 45 (RV.lit 1 1) data 1 _ ltac:(lia) ltac:(lia)
   ltac:(split;[lia|reflexivity]) G) as A.
 pose proof (LoadAddress.combine d st 46 46 one one _ _ ltac:(lia) ltac:(lia) A A) as B.
 pose proof (LoadAddress.combine d st 92 92 two two _ _ ltac:(lia) ltac:(lia) B B) as C.
 eexists. split;[exact C|].
 repeat (rewrite cut_split by lia;cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
 exact (MatchExtract.nested _ 576 45 1 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma silent d st (H:observed d st): (word st 268507=3 -> word st 268505=0) ->
 word st 268528=0 -> cut (word st 277041) 1 4=0.
Proof.
 intros A B.
 assert (S:drives (L 194566 461 197) 184 merge) by (vm_compute;reflexivity).
 assert (O:drives (L 277041 470 675) 184 (VExprCond (node 194556) (node 194566) slots)) by (vm_compute;reflexivity).
 assert (W:atwidth (L 194556 466 663) 1) by (vm_compute;repeat constructor;discriminate).
 assert (M:atwidth (L 194565 457 948) 184) by (vm_compute;repeat constructor;discriminate).
 assert (Q:good d st 184 (node 194565) (word st 194565)) by exact (PhysicalPc.get _ _ H _ _ _ _ M).
 destruct (old d st H) as [U V]. destruct (packet d st H) as [x [X Y]].
 pose proof (clear_bits d st 184 ltac:(lia) _ _ _ _ Q X) as P.
 pose proof (clear_bits d st 184 ltac:(lia) _ _ _ _ (invert d st 184 _ _ Q) U) as R.
 pose proof (wiring _ _ H _ _ _ _ _ _ S ltac:(lia) (set_bits d st 184 ltac:(lia) _ _ _ _ P R)) as T.
 pose proof (ExLoadResponse.conditional _ _ H _ 184 _ _ _ _ _ _ ltac:(lia) O (tap_bit _ _ H _ _ _ W) T U) as F.
 cbv [id] in F. rewrite F. destruct (flag st 194556);[|exact (V B)].
 unfold cut at 1. rewrite PipelineLoadMerge.slice. fold (cut (Z.land (word st 194565) x) 1 4).
 change (Z.lor (cut (Z.land (word st 194565) x) 1 4) (cut (Z.land (2^184-1-word st 194565) (before st)) 1 4)=0).
 rewrite !part,(V B),Z.land_0_r,Z.lor_0_r,Y.
 destruct (Z.eq_dec (cut (word st 194537) 621 2) 3) as [E|E].
 - rewrite (PipelineLoadHeldMmLlcHeld.pop _ _ H A E). apply Z.land_0_r.
 - rewrite (PipelineLoadHeldMmLlcShift.offset _ _ H E). apply Z.land_0_l.
Qed.
End PipelineLoadHeldMmLlcPreempt.
