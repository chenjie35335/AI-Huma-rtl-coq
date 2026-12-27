From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
Import Bus ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScPrefix HumaDutStqFastTypeScGrow.
From Huma Require Import HumaDutNpcDeepLdIqRpMask HumaDutNpcDeepLdIqRpEncode.
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck.
Module NpcDeepLdIqRpPrefix.
Import StqFastTypeScPrefix StqFastTypeScGrow ExLoadBits NpcDeepLdIqRpMask.
Definition pre i:=nth i [(L 157145 325 180);(L 157226 357 313);(L 157307 384 230);(L 157388 417 46)] (L 0 0 0).
Definition start_pin i:=nth i [(L 157138 298 840);(L 157219 343 23);(L 157300 360 469);(L 157381 392 808)] (L 0 0 0).
Definition neg i:=nth i [(L 157146 329 462);(L 157227 358 143);(L 157308 386 212);(L 157389 418 662)] (L 0 0 0).
Definition scale (i:nat):=if Nat.eqb i 0 then 128 else 64.
Definition source j:=if Nat.eqb j 0 then low (start_pin j) 128 64 else op (start_pin j).
Definition request st j:=word st (id (start_pin j)).
Lemma facts j : (j<4)%nat ->
 atwidth (pre j) 64 /\
 drives (neg j) 64 (invert (RV.resize 64 (up (pre j) 64 1))) /\
 drives (selection j) 64 (both (source j) (op (neg j))).
Proof. intro J. do 4 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition table j:=nth j [[(L 157140 302 725);(L 157141 306 449);(L 157142 309 202);(L 157143 316 29);(L 157144 322 733);(L 157145 325 180)];[(L 157220 346 75);(L 157221 348 249);(L 157223 352 206);(L 157224 355 283);(L 157225 356 171);(L 157226 357 313)];[(L 157302 365 135);(L 157303 378 36);(L 157304 380 157);(L 157305 381 597);(L 157306 383 766);(L 157307 384 230)];[(L 157382 395 567);(L 157383 403 223);(L 157385 406 507);(L 157386 411 546);(L 157387 415 712);(L 157388 417 46)]] [].
Definition used:=[298;302;306;309;316;322;325;343;346;348;352;355;356;357;360;365;378;380;381;383;384;392;395;403;406;411;415;417]%nat.
Definition bitmap:=map (fun n=>existsb (Nat.eqb n) used) (seq 0 425).
Fixpoint testrow f n w l xs last:= match xs with
 | []=> (w=?64) && (id l=?id last)
 | k::ys=> (0<?w) && (w<?64) && NpcBankCheck.drive f k 64 (stage l n w) &&
    testrow f 64 (w+w) k ys last end.
Lemma checked : let f:=ResultCheck.cache bitmap in
 forallb (fun j=>NpcBankCheck.widthb f (start_pin j) (scale j) &&
    testrow f (scale j) 1 (start_pin j) (table j) (pre j)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma run xs n w l last x: testrow (ResultCheck.cache bitmap) n w l xs last=true ->
 atwidth l n -> 64<=n<2^32 -> span x w (word st (id l)) -> span x 64 (word st (id last)).
Proof.
 revert n w l. induction xs as [|k ys IH];intros n w l T W N A;cbn [testrow] in T.
 - rewrite andb_true_iff,!Z.eqb_eq in T. destruct T as [U V]. now rewrite U,V in A.
 - destruct (andb_prop _ _ T) as [Z0 R]. destruct (andb_prop _ _ Z0) as [V D].
   rewrite andb_true_iff,!Z.ltb_lt in V. apply NpcBankCheck.drive_ok in D.
   exact (IH 64 (w+w) k R (width_of _ _ _ D) ltac:(lia) (expand _ _ H _ _ _ _ _ W V N D A)).
Qed.
Lemma prefix j : (j<4)%nat -> span (request st j) 64 (word st (id (pre j))).
Proof.
 intro J. destruct (andb_prop _ _ (proj1 (forallb_forall _ _) checked j ltac:(apply in_seq;lia))) as [W T].
 exact (run (table j) (scale j) 1 (start_pin j) (pre j) (request st j) T (NpcBankCheck.width_ok _ _ _ W) ltac:(unfold scale;destruct (Nat.eqb j 0);lia) (base _)).
Qed.
Lemma raw_value j : (j<4)%nat -> models d st 64 (source j) (test (request st j mod 2^64)).
Proof.
 intro J.
 assert (Y:atwidth (start_pin j) (scale j)) by (do 4 (destruct j;[vm_compute;auto|]);lia).
 unfold source,request,scale in *. destruct (Nat.eqb j 0).
 - exact (from_good _ _ _ _ _ (least _ _ H _ 128 64 Y ltac:(lia) ltac:(lia))).
 - pose proof (PhysicalPc.get _ _ H _ _ _ _ Y) as V.
   rewrite (Z.mod_small _ _ (proj1 V)). exact (from_good d st 64 (op (start_pin j)) _ V).
Qed.
Lemma picked j i : (j<4)%nat -> 0<=i<64 ->
 chosen j st i = Z.testbit (single (request st j) (word st (id (pre j)))) i.
Proof.
 intros J I. destruct (facts j J) as [W [D M]].
 pose proof (rising d st H (pre j) 64 1 W ltac:(lia) ltac:(lia)) as U.
 pose proof (inverted d st _ _ _ (sized d st 64 _ _ ltac:(lia)
   (from_good d st _ _ _ U))) as A.
 pose proof (drive d st H (neg j) 64 _ _ ltac:(lia) D A) as B.
 pose proof (referenced d st H (neg j) 64 _ (width_of _ _ _ D) B) as C.
 pose proof (drive d st H (selection j) 64 _ _ ltac:(lia) M
   (conjunction d st _ _ _ _ _ (raw_value j J) C) i I) as F.
 unfold single. rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.lnot_spec by lia. exact F.
Qed.
Theorem scheduled j : (j<4)%nat -> Z.testbit (word st (id (pre j))) 63=true ->
 let x:=word st (id (encoder j)) in 0<=x<64 /\ Z.testbit (request st j) x=true.
Proof.
 intros J R. destruct (earliest _ _ (prefix j J) R) as [x [X [W P]]].
 cbv zeta. rewrite (NpcDeepLdIqRpEncode.encoded j J _ _ H x X (fun i I=>eq_trans (picked j i J I) (P i I))). auto.
Qed.
End Logic.
End NpcDeepLdIqRpPrefix.
