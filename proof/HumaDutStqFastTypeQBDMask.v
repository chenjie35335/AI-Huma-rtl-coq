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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobMask HumaDutReadRoute.

From Huma Require Import HumaDutGprPermitPins HumaDutArbKill HumaDutCsrIrq.
Import GprPermitFast.
From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutStqFastTypeQBDFf.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBDFf HumaDutNpcDeepTagBits.
Module StqFastTypeQBDMask.
Import ReadZero WbRobMask.
Definition drives_b (f:lookup_fn) l w e :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn j u false None x) => (j =? id l) && (u =? w) && StqFastTypeQPins.same x (RV.resize w e)
 | _=>false end.
Lemma drives_ok ps l w e : drives_b (cache ps) l w e=true -> drives l w e.
Proof.
 unfold drives_b,drives. rewrite cache_ok.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (StqFastTypeQPins.sound _ _ X).
Qed.
Record chain:=R {land32:link; conflict:link; killed:link}.
Definition rows:=[
 R (ReadZero.L 31575 762 682) (ReadZero.L 31576 764 553) (ReadZero.L 31577 765 667);
 R (ReadZero.L 31633 762 684) (ReadZero.L 31634 764 555) (ReadZero.L 31635 765 668);
 R (ReadZero.L 31692 762 686) (ReadZero.L 31693 764 557) (ReadZero.L 31694 765 669);
 R (ReadZero.L 31751 762 688) (ReadZero.L 31752 764 559) (ReadZero.L 31753 765 670);
 R (ReadZero.L 31809 762 690) (ReadZero.L 31810 764 561) (ReadZero.L 31811 765 671);
 R (ReadZero.L 31867 762 692) (ReadZero.L 31868 764 563) (ReadZero.L 31869 765 672);
 R (ReadZero.L 31924 762 694) (ReadZero.L 31926 764 565) (ReadZero.L 31927 765 673);
 R (ReadZero.L 31982 762 696) (ReadZero.L 31983 764 567) (ReadZero.L 31985 765 674);
 R (ReadZero.L 32039 762 698) (ReadZero.L 32040 764 569) (ReadZero.L 32041 765 675);
 R (ReadZero.L 32095 762 700) (ReadZero.L 32096 764 571) (ReadZero.L 32097 765 676);
 R (ReadZero.L 32152 762 702) (ReadZero.L 32153 764 573) (ReadZero.L 32154 765 677);
 R (ReadZero.L 32210 762 704) (ReadZero.L 32211 764 575) (ReadZero.L 32212 765 678);
 R (ReadZero.L 32267 762 706) (ReadZero.L 32268 764 577) (ReadZero.L 32269 765 679);
 R (ReadZero.L 32323 762 708) (ReadZero.L 32324 764 579) (ReadZero.L 32325 765 680);
 R (ReadZero.L 32380 762 710) (ReadZero.L 32381 764 581) (ReadZero.L 32382 765 681);
 R (ReadZero.L 32437 762 712) (ReadZero.L 32438 764 583) (ReadZero.L 32439 765 682)].
Definition ps:=[762;764;765;766]%nat.
Definition z:=L 0 0 0.
Definition at_row i:=nth i rows (R z z z).
Definition deps i:=let x:=StqFastTypeQBStdCond.result (StqFastTypeQBStdWire.item i) in Tap (id x) 165 (Some 38) (ReadZero.page x) (idx x).
Definition accept i:=StqFastTypeQBDFf.allow (StqFastTypeQBDFf.state i).
Definition check f i:=
 let p:=at_row i in
 drives_b f (land32 p) 32 (VExprBinOp VBinBAnd (tap_expr 32 (deps i)) (node 165934)) &&
 drives_b f (conflict p) 1 (VExprUniOp VUniOr (op (land32 p))) &&
 drives_b f (killed p) 1 (la (node 7241) (op (conflict p))) &&
 drives_b f (accept i) 1 (VExprUniOp VUniNot (op (killed p))).
Lemma cert : let f:=cache ps in forallb (check f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma detected d st i : observed d st -> (i<16)%nat ->
 flag st (id (accept i))=true -> flag st 89879=false -> flag st 236994=true ->
 Z.land (pick st 32 (deps i)) (word st 165934)=0.
Proof.
 intros H I Y F K.
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 16 0 i) ltac:(lia))) as T.
 unfold check in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[[A B] C] D].
 assert (P:proper 32 (deps i)).
 { split;[exact (width_of _ _ _ (proj1 (proj2 (proj2 (StqFastTypeQBStdWire.wires _ I)))))|].
   change (0<=38 /\ 38+32<=165 /\ 165<2^32);lia. }
 pose proof (ArbKill.conflict _ _ H _ _ _ P (drives_ok _ _ _ _ A)
   (drives_ok _ _ _ _ B)) as W.
 pose proof (ArbKill.invert _ _ H 175015 288 208 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as N.
 pose proof (CsrIrq.land _ _ H 7241 295 220 236994 175015 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) N) as M.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (drives_ok _ _ _ _ C) M W) as G.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ (drives_ok _ _ _ _ D) G) as L0.
 rewrite (ReadRoute.bit_value _ _ _ _ L0),F,K,!andb_true_l,negb_involutive,Z.eqb_eq in Y.
 exact Y.
Qed.
Definition bits i := StqFastTypeQBStdCond.flags (StqFastTypeQBStdWire.item i).
Definition gates f i:=GprPermitFast.drives_b f (bits i) 32 (NpcDeepTagBits.gate (deps i)).
Lemma all : let f:=WbRobMask.cache [762;763]%nat in forallb (gates f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<16)%nat -> drives (bits i) 32 (NpcDeepTagBits.gate (deps i)).
Proof.
 intros I. exact (GprPositiveMask.extract _ _ _ _ (proj1 (forallb_forall _ _) all i (proj2 (in_seq 16 0 i) ltac:(lia)))).
Qed.
End StqFastTypeQBDMask.
