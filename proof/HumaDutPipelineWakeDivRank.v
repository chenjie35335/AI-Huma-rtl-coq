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

Module PipelineWakeDivRank.
Definition free (a b:bool):=Z.b2z a+2*Z.b2z b.
Definition low (a b:bool):=if a then 1 else if b then 2 else 0.
Definition take (a b x:bool):=if x then low a b else 0.
Definition second a b x:=low (a && negb x) (b && (a || negb x)).
Lemma ranks d st : observed d st ->
 let a:=flag st 7338 in let b:=flag st 7361 in
 let x:=flag st 7250 in let y:=flag st 7265 in
 rd d st 7325=value 2 (take a b x) /\ rd d st 7331=value 2 (if y then second a b x else 0).
Proof.
 intros H a b x y.
 pose proof (tap_bit _ _ H 7338 67 589 ltac:(vm_compute;auto)) as H7338. fold a in H7338. unfold PhysicalGuard.read in H7338.
 pose proof (tap_bit _ _ H 7361 68 235 ltac:(vm_compute;auto)) as H7361. fold b in H7361. unfold PhysicalGuard.read in H7361.
 pose proof (tap_bit _ _ H 7250 507 243 ltac:(vm_compute;auto)) as H7250. fold x in H7250. unfold PhysicalGuard.read in H7250.
 pose proof (tap_bit _ _ H 7265 507 314 ltac:(vm_compute;auto)) as H7265. fold y in H7265. unfold PhysicalGuard.read in H7265.
 assert (H7321:rd d st 7321=value 2 (3-free a b)).
 { apply (Frame.compute _ _ H 7321 2 103 175 (VExprUniOp VUniNeg (RV.resize 2 (join 2 1 (node 7361) (node 7338)))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7361,H7338. destruct a,b;reflexivity. }
 unfold rd in H7321.
 assert (H7323:rd d st 7323=value 2 ((-free a b) mod 4)).
 { apply (Frame.compute _ _ H 7323 2 107 402 (VExprBinOp VBinAdd (node 7321) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7321. destruct a,b;reflexivity. }
 unfold rd in H7323.
 assert (H7324:rd d st 7324=value 2 (low a b)).
 { apply (Frame.compute _ _ H 7324 2 114 78 (VExprBinOp VBinBAnd (join 2 1 (node 7361) (node 7338)) (node 7323)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7361,H7338,H7323. destruct a,b;reflexivity. }
 unfold rd in H7324.
 assert (H7325:rd d st 7325=value 2 (take a b x)).
 { apply (Frame.compute _ _ H 7325 2 509 442 (VExprBinOp VBinBAnd (node 7324) (join 2 1 (node 7250) (node 7250))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7324,H7250. destruct a,b,x;reflexivity. }
 unfold rd in H7325.
 assert (H7326:rd d st 7326=value 2 (3-take a b x)).
 { apply (Frame.compute _ _ H 7326 2 511 483 (VExprUniOp VUniNeg (RV.resize 2 (node 7325))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7325. destruct a,b,x;reflexivity. }
 unfold rd in H7326.
 assert (H7327:rd d st 7327=value 2 ((free (a && negb x) (b && (a || negb x))))).
 { apply (Frame.compute _ _ H 7327 2 513 554 (VExprBinOp VBinBAnd (join 2 1 (node 7361) (node 7338)) (node 7326)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7361,H7338,H7326. destruct a,b,x;reflexivity. }
 unfold rd in H7327.
 assert (H7328:rd d st 7328=value 2 (3-(free (a && negb x) (b && (a || negb x))))).
 { apply (Frame.compute _ _ H 7328 2 517 655 (VExprUniOp VUniNeg (RV.resize 2 (node 7327))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7327. destruct a,b,x;reflexivity. }
 unfold rd in H7328.
 assert (H7329:rd d st 7329=value 2 ((-(free (a && negb x) (b && (a || negb x)))) mod 4)).
 { apply (Frame.compute _ _ H 7329 2 519 474 (VExprBinOp VBinAdd (node 7328) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7328. destruct a,b,x;reflexivity. }
 unfold rd in H7329.
 assert (H7330:rd d st 7330=value 2 (second a b x)).
 { apply (Frame.compute _ _ H 7330 2 521 560 (VExprBinOp VBinBAnd (node 7327) (node 7329)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7327,H7329. destruct a,b,x;reflexivity. }
 unfold rd in H7330.
 assert (H7331:rd d st 7331=value 2 (if y then second a b x else 0)).
 { apply (Frame.compute _ _ H 7331 2 523 486 (VExprBinOp VBinBAnd (node 7330) (join 2 1 (node 7265) (node 7265))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,RV.resize,RV.cast,node. cbn [evalExpr]. rewrite H7330,H7265. destruct a,b,x,y;reflexivity. }
 unfold rd in H7331.
 exact (conj H7325 H7331).
Qed.
End PipelineWakeDivRank.
