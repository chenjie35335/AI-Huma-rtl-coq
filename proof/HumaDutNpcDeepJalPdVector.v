From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Bus Select ReadZero.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.

From Huma Require Import HumaDutNpcDeepJalFifoBits.

From Huma Require Import HumaDutNpcDeepJalPdKind HumaDutStqFastTypeQBBlocked HumaDutStateNextOnehot
 HumaDutReclaim.

Module NpcDeepJalPdVector.
Import NpcDeepJalPdKind.
Definition leaf (b:bool) l:=if b then NpcDeepJalFifoBits.corrected l else
 let k:=relative l in Tap (id k) 1 None (ReadZero.page k) (idx k).
Definition v b l:=Wire 1 (leaf b l).
Definition pack8 b:=Cat (Cat (Cat (v b 7) (v b 6)) (Cat (v b 5) (v b 4)))
 (Cat (Cat (v b 3) (v b 2)) (Cat (v b 1) (v b 0))).
Definition bits st b:=val st (pack8 b).
Lemma checked b:valid (pack8 b).
Proof. destruct b;vm_compute;repeat constructor;discriminate. Qed.
Lemma locate b l : 0<=l<8 -> field (pack8 b) l 1=Some (Some (leaf b l)).
Proof.
 intro L. assert (E:l=Z.of_nat (Z.to_nat l)) by lia. rewrite E. remember (Z.to_nat l) as n.
 do 8 (destruct n;[reflexivity|]);lia.
Qed.
Lemma at_bit d st b l : observed d st -> 0<=l<8 ->
 Z.testbit (bits st b) l=if b then taken st l else flag st (id (relative l)).
Proof.
 intros H L. rewrite <-Reclaim.extract by lia.
 pose proof (ArbBus.slice d st (pack8 b) l 1 _ H (checked b) ltac:(lia) ltac:(lia)
   ltac:(change (l+1<=8);lia) (locate _ _ L)) as E.
 unfold bits. change ((StqWrite.cut (val st (pack8 b)) l 1=?1)=(if b then taken st l else flag st (id (relative l)))).
 rewrite E. destruct b;reflexivity.
Qed.
Lemma nonzero d st e x k p n l : observed d st -> 0<=l<8 ->
 row_at cells p n=Some (assignment k 1 (VExprUniOp VUniOr e)) ->
 good d st 8 e x -> Z.testbit x l=true -> PhysicalGuard.read d st k true.
Proof.
 intros H L W [B V] X. assert (N:x<>0) by (intro D;rewrite D,Z.bits_0 in X;discriminate).
 apply (compute _ _ H _ _ _ _ _ _ W).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
 change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^8)=?0)) mod 2) mod 2) 1)=value 1 1).
 rewrite (Z.mod_small _ _ B),(proj2 (Z.eqb_neq _ _) N). reflexivity.
Qed.
Lemma priority d st : observed d st ->
 word st 172987=Z.land (bits st true) ((-bits st true) mod 2^8).
Proof.
 intro H. pose proof (ArbBus.evaluate d st _ H (checked true)) as G.
 set (x:=bits st true). change (good d st 8 (expr (pack8 true)) x) in G.
 pose proof (proj1 G) as B. change (0<=x<256) in B.
 pose proof (@StqFastTypeQBBlocked.invert8 d st H (expr (pack8 true)) x 172985 323 649 ltac:(vm_compute;reflexivity) G) as [C I].
 assert (A:good d st 8 (node 172986) ((256-x) mod 256)).
 { split;[apply Z.mod_pos_bound;lia|].
   apply (compute d st H 172986 8 327 18 (VExprBinOp VBinAdd (node 172985) (RV.lit 8 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast,node in I|-*. cbn [evalExpr sfbits] in I|-*. rewrite I.
   change (value 8 (Z.land (((255-x) mod 256 + 1) mod 256 mod 256) 255) = value 8 ((256-x) mod 256)).
   rewrite (Z.mod_small (255-x) 256 ltac:(lia)),Zmod_mod.
   replace (255-x+1) with (256-x) by lia. change 255 with (Z.ones 8).
   rewrite Z.land_ones by lia. change (2^8) with 256. now rewrite Zmod_mod. }
 replace (256-x) with (-x+1*256) in A by lia. rewrite Z.mod_add in A by lia.
 exact (StateNextOnehot.band d st H (L 172987 332 0) (expr (pack8 true)) (node 172986) _ _ ltac:(vm_compute;reflexivity) G A).
Qed.
End NpcDeepJalPdVector.
