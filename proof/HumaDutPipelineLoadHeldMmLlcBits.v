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
Module PipelineLoadHeldMmLlcBits.
Lemma combine d st (H:observed d st) w x y z:
 0<w -> drives z w (VExprBinOp VBinBOr (op x) (op y)) ->
 atwidth x w -> atwidth y w ->
 word st (id z)=Z.lor (word st (id x)) (word st (id y)).
Proof.
 intros W D X Y. exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ D W
   (set_bits d st w W (op x) (op y) _ _ (PhysicalPc.get _ _ H _ _ _ _ X) (PhysicalPc.get _ _ H _ _ _ _ Y)))).
Qed.
Definition spread w e:=let h:=join 2 1 e e in if w=?2 then h else join 4 2 h h.
Lemma mask_gate d st (H:observed d st) w x y e b:
 w=2 \/ w=4 -> drives y w (VExprBinOp VBinBAnd (op x) (spread w e)) ->
 atwidth x w -> ev d st e=value 1 (Z.b2z b) ->
 word st (id y)=if b then word st (id x) else 0.
Proof.
 intros W D X E. pose proof (PhysicalPc.get _ _ H _ _ _ _ X) as G.
 assert (T:good d st w (spread w e) (if b then Z.ones w else 0)).
 { pose proof (evaluate_join _ _ 1 e e _ _ ltac:(lia) E E) as J.
   pose proof (evaluate_join _ _ 2 _ _ _ _ ltac:(lia) J J) as K.
   destruct W as [->| ->];destruct b;split;try (cbn;lia);[exact J|exact J|exact K|exact K]. }
 assert (P:0<w) by lia.
 rewrite (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ D P (clear_bits d st w P (op x) _ _ _ G T))).
 destruct b;[rewrite Z.land_ones by lia;exact (Z.mod_small _ _ (proj1 G))|apply Z.land_0_r].
Qed.
Definition mask w b i:=spread w (tap_expr 1 (ReadZero.t b 8 i)).
Lemma gate d st (H:observed d st) w x y b i:
 w=2 \/ w=4 -> drives y w (VExprBinOp VBinBAnd (op x) (mask w b i)) ->
 atwidth x w -> atwidth b 8 -> 0<=i<8 ->
 word st (id y)=if bitSlice (word st (id b)) i (i+1)=?1 then word st (id x) else 0.
Proof.
 intros W D X Y I. apply (mask_gate _ _ H _ _ _ _ _ W D X).
 assert (B:Bus.proper 1 (ReadZero.t b 8 i)).
 { split;[exact Y|]. cbv [ReadZero.t offset size];lia. }
 destruct (good_tap _ _ H 1 _ ltac:(lia) B) as [V E].
 change (0<=bitSlice (word st (id b)) i (i+1)<2) in V.
 change (ev d st (tap_expr 1 (ReadZero.t b 8 i))=value 1 (bitSlice (word st (id b)) i (i+1))) in E.
 rewrite E. destruct (Z.eqb_spec (bitSlice (word st (id b)) i (i+1)) 1);f_equal;cbn;lia.
Qed.
End PipelineLoadHeldMmLlcBits.
