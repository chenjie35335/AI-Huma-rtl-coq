From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutExAluEnable HumaDutExMulDispatch HumaDutExMulIssue.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2
 HumaDutExAluDispatch3 HumaDutExMulCapture HumaDutArbKill HumaDutCsrIrq.
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5
 HumaDutStqFastTypeQBHeldFeedback HumaDutGprIqLayout.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskEdge HumaDutStqFastTypeQBHeldStage HumaDutStqFastTypeQBHeldLaunch HumaDutStqFastTypeQBHeldSelectAlu HumaDutReadRoute.
Module StqFastTypeQBHeldMaskGate.
Import ReadZero ExMulCapture ExAluEnable StqFastTypeQBHeldMaskEdge StqFastTypeQBHeldStage.
Definition gate p x m :=
 proper 32 (direct x 32) /\
 drives m 32 (VExprBinOp VBinBAnd (tap_expr 32 (direct x 32)) (node 165934)) /\
 drives (overlap p) 1 (VExprUniOp VUniOr (op m)).
Definition wired l p a f t x m b :=
 setup p /\ holds p b /\ id (fire p)=StqFastTypeQBHeldSelectAlu.fire l /\
 id (held p)=StqFastTypeQBHeldSelectAlu.held l /\
 ExMulDispatch.checked a /\ ExMulIssue.chosen (ExMulDispatch.pack a) (fire p) f t /\
 connected a f t x (GprIqLayout.arg l) /\ gate p x m.
Lemma all l : (l<6)%nat -> exists p a f t x m b, wired l p a f t x m b.
Proof.
 intro U. destruct l as [|[|[|[|[|[|l]]]]]];[| | | | | |lia].
 - exists ExAluDispatch0.port,ExAluDispatch0.path,ExAluDispatch0.fresh,ExAluDispatch0.old,(L 236559 849 587),(L 52747 59 113),(L 52757 355 258).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch0.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch0.captured|]. split;[exact ExAluDispatch0.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch1.port,ExAluDispatch1.path,ExAluDispatch1.fresh,ExAluDispatch1.old,(L 236733 849 761),(L 52798 59 116),(L 52814 339 155).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch1.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch1.captured|]. split;[exact ExAluDispatch1.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch2.port,ExAluDispatch2.path,ExAluDispatch2.fresh,ExAluDispatch2.old,(L 236791 849 819),(L 52834 59 118),(L 52850 355 263).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch2.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch2.captured|]. split;[exact ExAluDispatch2.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch3.port,ExAluDispatch3.path,ExAluDispatch3.fresh,ExAluDispatch3.old,(L 236849 849 877),(L 52870 59 120),(L 52887 339 160).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch3.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch3.captured|]. split;[exact ExAluDispatch3.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch4.port,ExAluDispatch4.path,ExAluDispatch4.fresh,ExAluDispatch4.old,(L 236878 849 906),(L 52892 59 121),(L 52908 312 153).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch4.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch4.captured|]. split;[exact ExAluDispatch4.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch5.port,ExAluDispatch5.path,ExAluDispatch5.fresh,ExAluDispatch5.old,(L 236269 849 297),(L 52913 59 122),(L 52929 312 155).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch5.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch5.captured|]. split;[exact ExAluDispatch5.chosen|].
   vm_compute;repeat constructor;discriminate.
Qed.
Lemma intact d st p b x m :
 observed d st -> setup p -> holds p b -> gate p x m ->
 flag st (id (held p))=true -> flag st 236994=true ->
 Z.land (word st (id x)) (word st 165934)=0.
Proof.
 intros H (_&_&_&V&_&_&_&_&_&_&_&K&Y&G&A) [X Z] [T [W M]] E F.
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ Z (width_of _ _ _ A) X E)) as D.
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ A (width_of _ _ _ Y) (width_of _ _ _ G) D)) as U.
 pose proof (ArbKill.conflict _ _ H _ _ _ T W M) as R.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ K
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) R) as O.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ G O) as N.
 rewrite (ReadRoute.bit_value _ _ _ _ N),F,andb_true_l,negb_involutive,Z.eqb_eq in U. exact U.
Qed.
End StqFastTypeQBHeldMaskGate.
