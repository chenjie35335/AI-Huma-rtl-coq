From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Module StqFastTypeQBWakeRank.
Lemma ranks d st : observed d st ->
 let x:=flag st 7242 in let y:=flag st 7258 in
 rd d st 7289=value 2 (Z.b2z x) /\ rd d st 7296=value 2 (if y then if x then 2 else 1 else 0).
Proof.
 intros H x y.
 pose proof (tap_bit _ _ H 7242 507 208 ltac:(vm_compute;auto)) as X. fold x in X.
 pose proof (tap_bit _ _ H 7258 507 279 ltac:(vm_compute;auto)) as Y. fold y in Y.
 unfold PhysicalGuard.read in X,Y.
 assert (H7286:rd d st 7286=value 2 (0)).
 { apply (Frame.compute _ _ H 7286 2 0 268 (VExprUniOp VUniNeg (RV.resize 2 (RV.lit 2 3))) _ ltac:(vm_compute;reflexivity)).
   reflexivity. }
 unfold rd in H7286.
 assert (H7287:rd d st 7287=value 2 (1)).
 { apply (Frame.compute _ _ H 7287 2 3 667 (VExprBinOp VBinAdd (node 7286) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7286. reflexivity. }
 unfold rd in H7287.
 assert (H7288:rd d st 7288=value 2 (1)).
 { apply (Frame.compute _ _ H 7288 2 21 76 (VExprBinOp VBinBAnd (RV.lit 2 3) (node 7287)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7287. reflexivity. }
 unfold rd in H7288.
 assert (H7289:rd d st 7289=value 2 (Z.b2z x)).
 { apply (Frame.compute _ _ H 7289 2 509 126 (VExprBinOp VBinBAnd (node 7288) (join 2 1 (node 7242) (node 7242))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7288,X. destruct x;reflexivity. }
 unfold rd in H7289.
 assert (H7290:rd d st 7290=value 2 (if x then 2 else 3)).
 { apply (Frame.compute _ _ H 7290 2 511 164 (VExprUniOp VUniNeg (RV.resize 2 (node 7289))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7289. destruct x;reflexivity. }
 unfold rd in H7290.
 assert (H7291:rd d st 7291=value 2 (if x then 2 else 3)).
 { apply (Frame.compute _ _ H 7291 2 513 237 (VExprBinOp VBinBAnd (RV.lit 2 3) (node 7290)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7290. destruct x;reflexivity. }
 unfold rd in H7291.
 assert (H7292:rd d st 7292=value 2 (Z.b2z x)).
 { apply (Frame.compute _ _ H 7292 2 517 342 (VExprUniOp VUniNeg (RV.resize 2 (node 7291))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7291. destruct x;reflexivity. }
 unfold rd in H7292.
 assert (H7293:rd d st 7293=value 2 (if x then 2 else 1)).
 { apply (Frame.compute _ _ H 7293 2 519 161 (VExprBinOp VBinAdd (node 7292) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7292. destruct x;reflexivity. }
 unfold rd in H7293.
 assert (H7294:rd d st 7294=value 2 (if x then 2 else 1)).
 { apply (Frame.compute _ _ H 7294 2 521 279 (VExprBinOp VBinBAnd (node 7291) (node 7293)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7291,H7293. destruct x;reflexivity. }
 unfold rd in H7294.
 assert (H7296:rd d st 7296=value 2 (if y then if x then 2 else 1 else 0)).
 { apply (Frame.compute _ _ H 7296 2 523 205 (VExprBinOp VBinBAnd (node 7294) (join 2 1 (node 7258) (node 7258))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7294,Y. destruct x,y;reflexivity. }
 unfold rd in H7296.

 exact (conj H7289 H7296).
Qed.
End StqFastTypeQBWakeRank.
