From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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
Import Bus ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScPrefix.
From Huma Require Import HumaDutNpcDeepLdIqRpMask HumaDutNpcDeepLdIqRpEncode.

From Huma Require Import HumaDutNpcDeepLdIqRpPrefix HumaDutNpcDeepLdRotate.
Module NpcDeepLdIqRpPass.
Import StqFastTypeScPrefix ExLoadBits NpcDeepLdIqRpMask NpcDeepLdIqRpPrefix.
Definition back j:=nth j [(L 157218 339 184);(L 157299 360 102);(L 157380 391 376)] (L 0 0 0).
Definition bus j:=nth j [(L 157515 505 481);(L 157518 526 279);(L 157522 571 1141);(L 157527 624 305)] (L 0 0 0).
Definition index st j:=word st (id (encoder j)).
Definition active st j:=Z.testbit (word st (id (pre j))) 63=true.
Lemma pins j:(S j<4)%nat ->
 drives (back j) 64 (invert (RV.resize 64 (op (selection j)))) /\
 drives (start_pin (S j)) 64 (both (source j) (op (back j))).
Proof. intro J. do 3 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma step j x : (S j<4)%nat -> 0<=x<64 ->
 Z.testbit (request st (S j)) x = Z.testbit (request st j) x && negb (chosen j st x).
Proof.
 intros J X. destruct (pins _ J) as [D M].
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (shape j ltac:(lia))) as U.
 pose proof (inverted d st _ _ _ (sized d st 64 _ _ ltac:(lia)
   (from_good d st _ (op (selection j)) _ U))) as A.
 pose proof (drive d st H (back j) 64 _ _ ltac:(lia) D A) as B.
 pose proof (referenced d st H (back j) 64 _ (width_of _ _ _ D) B) as C.
 pose proof (drive d st H (start_pin (S j)) 64 _ _ ltac:(lia) M
   (conjunction d st _ _ _ _ _ (raw_value _ _ H j ltac:(lia)) C) x X) as F.
 unfold test in F. rewrite Z.mod_pow2_bits_low in F by lia. exact F.
Qed.
Lemma before j x : (j<4)%nat -> 0<=x<64 -> Z.testbit (request st j) x=true ->
 Z.testbit (word st 157138) x=true /\ forall l,(l<j)%nat -> chosen l st x=false.
Proof.
 intros J X. induction j as [|j IH].
 - intro T. split;[exact T|intros;lia].
 - rewrite (step j x J X),andb_true_iff,negb_true_iff. intros [A B].
   destruct (IH ltac:(lia) A) as [F G]. split;auto. intros l L.
   destruct (Nat.eq_dec l j) as [->|U];[exact B|apply G;lia].
Qed.
Lemma chosen_here j : (j<4)%nat -> active st j -> chosen j st (index st j)=true.
Proof.
 intros J R. destruct (earliest _ _ (prefix _ _ H j J) R) as [x [X [W P]]].
 unfold index. rewrite (NpcDeepLdIqRpEncode.encoded j J _ _ H x X (fun i I=>eq_trans (picked _ _ H j i J I) (P i I))).
 rewrite (picked _ _ H j x J X),(P x X),Z.eqb_refl. reflexivity.
Qed.
Lemma unique j l : (l<j<4)%nat -> active st j -> active st l -> index st l<>index st j.
Proof.
 intros J A B E. destruct (scheduled _ _ H j ltac:(lia) A) as [X T].
 pose proof (chosen_here l ltac:(lia) B) as D. rewrite E in D.
 pose proof (proj2 (before j _ ltac:(lia) X T) l ltac:(lia)) as F. unfold index in D. congruence.
Qed.
Lemma addr_eq j:(j<4)%nat ->
 word st (id (bus j)) = (index st j+NpcDeepLdRotate.head st) mod 64.
Proof.
 intro J.
 assert (W:atwidth (encoder j) 6 /\ drives (bus j) 6 (VExprBinOp VBinAdd (op (encoder j)) (node 247229)))
    by (do 4 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia).
 destruct W as [W D].
 destruct (PhysicalPc.get d st H 247229 6 856 719 ltac:(vm_compute;auto)) as [Y B].
 destruct (PhysicalPc.get d st H _ _ _ _ W) as [X A].
 pose proof (Frame.compute _ _ H _ _ _ _ _ ((index st j+NpcDeepLdRotate.head st) mod 64) D) as F.
 assert (C:ev d st (RV.resize 6 (VExprBinOp VBinAdd (op (encoder j)) (node 247229)))=value 6 ((index st j+NpcDeepLdRotate.head st) mod 64)).
 { change (ev d st (op (encoder j))=value 6 (word st (id (encoder j)))) in A. change (ev d st (node 247229)=value 6 (word st 247229)) in B. unfold ev,RV.resize,RV.cast,op,index,NpcDeepLdRotate.head in *. cbn [evalExpr] in *. rewrite A,B.
   set (x:=word st (id (encoder j))) in *. set (y:=word st 247229) in *.
   change (value 6 (Z.land (((x mod 2^6+y mod 2^6) mod 2^6) mod 2^6) (Z.ones 6))=value 6 ((x+y) mod 2^6)).
   rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small y) by lia;reflexivity. }
 specialize (F C). pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D))) as V. rewrite V in F. now inversion F.
Qed.
End Circuit.
End NpcDeepLdIqRpPass.
