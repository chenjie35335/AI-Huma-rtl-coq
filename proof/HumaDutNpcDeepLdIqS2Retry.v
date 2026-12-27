From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutRobFlags HumaDutPipelineWriteCache HumaDutPipelineWriteAgain.
Import HumaNative.
From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteValid HumaDutStq
 HumaDutLoadAddress.
Module NpcDeepLdIqS2Retry.
Import PipelineWriteCache PipelineWriteValid PipelineWriteBits.
Record lane:=M { unplayed:link; normal0:link; normal1:link; hi:link; lo:link; code:link; captured:link;
 incoming:link; can_forward:link; matching:link; via_fill:link; actual:link }.
Definition path i:=match i with
|14%nat=>M (L 184843 15 266) (L 184844 66 26) (L 184845 102 222) (L 324074 312 34) (L 324103 312 33) (L 324104 319 55) (L 193207 323 715) (L 193256 130 300) (L 193257 327 85) (L 193258 159 209) (L 193259 332 52) (L 280999 338 59)
|15%nat=>M (L 184903 15 267) (L 184904 66 27) (L 184905 102 223) (L 323974 327 84) (L 324003 327 83) (L 324006 332 51) (L 193214 338 58) (L 193262 130 301) (L 193264 342 84) (L 193265 159 210) (L 193266 345 60) (L 280997 348 51)
|16%nat=>M (L 184969 15 268) (L 184970 66 28) (L 184971 102 224) (L 323856 342 83) (L 323885 342 82) (L 323886 345 59) (L 193220 348 50) (L 193269 130 302) (L 193270 351 44) (L 193271 159 211) (L 193272 355 39) (L 280995 355 633)
|_=>M (L 185037 15 269) (L 185038 66 29) (L 185039 102 225) (L 323667 351 43) (L 323695 351 42) (L 323696 355 38) (L 193227 355 632) (L 193275 130 303) (L 193276 357 45) (L 193277 159 212) (L 193278 357 444) (L 280993 358 490)
end.
Definition prior i:=L (271422+(Z.of_nat i-14)) 874 (170+(i-14))%nat.
Definition ready i:=let p:=path i in
 drives (unplayed p) 1 (VExprUniOp VUniNot (tap_expr 1 (line7 retryV i))) /\
 drives (normal0 p) 1 (la (tap_expr 1 (line7 slotV i)) (op (unplayed p))) /\
 drives (normal1 p) 1 (la (op (normal0 p)) (op (PipelineWriteAgain.raw (PipelineWriteAgain.wires i)))) /\
 atwidth (hi p) 1 /\ atwidth (lo p) 1 /\
 drives (code p) 2 (VExprCond (op (normal1 p)) (join 2 1 (op (hi p)) (op (lo p))) (RV.lit 2 1)) /\
 atwidth (prior i) 2 /\ drives (captured p) 2 (VExprCond (op (hit i)) (op (code p)) (op (prior i))) /\
 atwidth (incoming p) 1 /\ proper 1 (t (captured p) 2 1) /\
 drives (can_forward p) 1 (la (op (incoming p)) (tap_expr 1 (t (captured p) 2 1))) /\
 atwidth (matching p) 1 /\ drives (via_fill p) 1 (la (op (can_forward p)) (op (matching p))) /\
 drives (actual p) 2 (VExprCond (op (via_fill p)) (RV.lit 2 0) (op (captured p))).
Lemma cert i:(14<=i<18)%nat -> ready i.
Proof. intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate. Qed.
Lemma conflict d st i:observed d st -> (14<=i<18)%nat ->
 flag st (id (hit i))=true -> rewind st i=true -> word st (id (actual (path i)))=1.
Proof.
 intros H I A R. destruct (PipelineWriteAgain.verify _ I) as (_&_&_&_&_&_&S&T&_&Y&_&_&P&_).
 destruct (cert _ I) as (U&N&M&K&F&C&D&G&J&B&W&X&Z&E).
 pose proof (tap7 d st retryV i H I T) as V. unfold rewind in R. rewrite R in V.
 pose proof (Stq.neg _ _ H (Stq.Pin (id (unplayed (path i))) (ReadZero.page (unplayed (path i))) (idx (unplayed (path i)))) _ _ U V) as V0.
 pose proof (logical d st H _ _ _ _ _ N (tap7 _ _ _ _ H I S) V0) as V1.
 rewrite andb_false_r in V1.
 pose proof (logical d st H _ _ _ _ _ M V1 (tap_bit _ _ H _ _ _ P)) as V2.
 pose proof (LoadAddress.combine d st 1 1 (op (hi (path i))) (op (lo (path i))) _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ K) (PhysicalPc.get _ _ H _ _ _ _ F)) as B0.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ false _ 1 ltac:(lia) C V2 B0 ltac:(split;[lia|reflexivity])) as Q.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ _ ltac:(lia) G
   (tap_bit _ _ H _ _ _ (width_of _ _ _ Y)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))
   (PhysicalPc.get _ _ H _ _ _ _ D)) as L.
 rewrite A,Q in L. pose proof (RobFlags.bit_at _ _ H _ B) as V3.
 assert (L0:pick st 1 (t (captured (path i)) 2 1)=0).
 { change (bitSlice (word st (id (captured (path i)))) 1 2=0). rewrite L. reflexivity. }
 rewrite L0 in V3.
 pose proof (logical d st H _ _ _ _ _ W (tap_bit _ _ H _ _ _ J) V3) as V4.
 rewrite andb_false_r in V4.
 pose proof (logical d st H _ _ _ _ _ Z V4 (tap_bit _ _ H _ _ _ X)) as V5.
 rewrite (ExLoadResponse.conditional _ _ H _ 2 _ _ _ false 0 _ ltac:(lia) E V5 ltac:(split;[lia|reflexivity])
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G))). exact L.
Qed.
End NpcDeepLdIqS2Retry.
