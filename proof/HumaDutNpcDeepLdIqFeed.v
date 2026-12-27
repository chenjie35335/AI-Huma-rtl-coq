From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExMulDispatch HumaDutExMulIssue
 HumaDutExMulMask.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2
 HumaDutExAluDispatch3.
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutGprIqLayout
 HumaDutWbRobRetained.

From Huma Require Import HumaDutGprLastPath HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutNpcDeepLdIqCarry.
Module NpcDeepLdIqFeed.
Import WbRobRetained ExMulMask ExMulDispatch NpcDeepLdIqCarry StqFastTypeQBHeldSelectAlu.
Definition lane (u:nat):=match u with
 | 0%nat => (ExAluDispatch0.path,ExAluDispatch0.more,ExAluDispatch0.old,ExAluDispatch0.fresh)
 | 1%nat => (ExAluDispatch1.path,ExAluDispatch1.more,ExAluDispatch1.old,ExAluDispatch1.fresh)
 | 2%nat => (ExAluDispatch2.path,ExAluDispatch2.more,ExAluDispatch2.old,ExAluDispatch2.fresh)
 | 3%nat => (ExAluDispatch3.path,ExAluDispatch3.more,ExAluDispatch3.old,ExAluDispatch3.fresh)
 | 4%nat => (ExAluDispatch4.path,ExAluDispatch4.more,ExAluDispatch4.old,ExAluDispatch4.fresh)
 | _ => (ExAluDispatch5.path,ExAluDispatch5.more,ExAluDispatch5.old,ExAluDispatch5.fresh) end.
Definition wires u:=fst(fst(fst(lane u))).
Definition extra u:=snd(fst(fst(lane u))).
Definition prev u:=snd(fst(lane u)).
Definition incoming u:=snd(lane u).
Definition high u:=match incoming u with Cat q _=>q|q=>q end.
Definition left u:=nth u [(L 333944 650 789);(L 333931 650 790);(L 333694 650 791);(L 333607 650 792);(L 333542 650 793);(L 333493 650 794)] (L 0 0 0).
Definition right u:=nth u [(L 332044 650 807);(L 331948 650 808);(L 331898 650 809);(L 331843 650 810);(L 331762 650 811);(L 331706 650 812)] (L 0 0 0).
Definition src1 st u:=word st (id (left u)).
Definition src2 st u:=word st (id (right u)).
Definition packet st u:=word st (GprIqLayout.arg u).
Lemma cert u: (u<6)%nat ->
 ExMulDispatch.checked (wires u) /\ ExAluIssue.valid (wires u) (extra u) /\
 pins (prev u) (wires u) (extra u) /\
 (exists l, id l=fire u /\ ExMulIssue.chosen (pack (wires u)) l (incoming u) (prev u)) /\
 atwidth (left u) 32 /\ atwidth (right u) 32 /\
 forall st,data st (incoming u)=ExMulIssue.packet257 (data st (high u)) (src1 st u) (src2 st u) (packet st u).
Proof.
 intro B. destruct u as [|[|[|[|[|[|u]]]]]];[| | | | | |lia].
 - refine (conj ExAluDispatch0.captured (conj ExAluDispatch0.extra_fields
     (conj _ (conj (ex_intro _ (ExAluEnable.fire ExAluDispatch0.port) (conj eq_refl ExAluDispatch0.chosen)) _))));[vm_compute;repeat split;first [left;discriminate|right;auto]|split;[vm_compute;auto|split;[vm_compute;auto|reflexivity]]].
 - refine (conj ExAluDispatch1.captured (conj ExAluDispatch1.extra_fields
     (conj _ (conj (ex_intro _ (ExAluEnable.fire ExAluDispatch1.port) (conj eq_refl ExAluDispatch1.chosen)) _))));[vm_compute;repeat split;first [left;discriminate|right;auto]|split;[vm_compute;auto|split;[vm_compute;auto|reflexivity]]].
 - refine (conj ExAluDispatch2.captured (conj ExAluDispatch2.extra_fields
     (conj _ (conj (ex_intro _ (ExAluEnable.fire ExAluDispatch2.port) (conj eq_refl ExAluDispatch2.chosen)) _))));[vm_compute;repeat split;first [left;discriminate|right;auto]|split;[vm_compute;auto|split;[vm_compute;auto|reflexivity]]].
 - refine (conj ExAluDispatch3.captured (conj ExAluDispatch3.extra_fields
     (conj _ (conj (ex_intro _ (ExAluEnable.fire ExAluDispatch3.port) (conj eq_refl ExAluDispatch3.chosen)) _))));[vm_compute;repeat split;first [left;discriminate|right;auto]|split;[vm_compute;auto|split;[vm_compute;auto|reflexivity]]].
 - refine (conj ExAluDispatch4.captured (conj ExAluDispatch4.extra_fields
     (conj _ (conj (ex_intro _ (ExAluEnable.fire ExAluDispatch4.port) (conj eq_refl ExAluDispatch4.chosen)) _))));[vm_compute;repeat split;first [left;discriminate|right;auto]|split;[vm_compute;auto|split;[vm_compute;auto|reflexivity]]].
 - refine (conj ExAluDispatch5.captured (conj ExAluDispatch5.extra_fields
     (conj _ (conj (ex_intro _ (ExAluEnable.fire ExAluDispatch5.port) (conj eq_refl ExAluDispatch5.chosen)) _))));[vm_compute;repeat split;first [left;discriminate|right;auto]|split;[vm_compute;auto|split;[vm_compute;auto|reflexivity]]].
Qed.
Lemma fields init env s j q u :
 DutTrace.legal init env s j -> (0<q<j)%nat -> (u<6)%nat -> flag (fst(s q)) (fire u)=true ->
 (forall v, (q<v<j)%nat -> flag (fst(s v)) (fire u)=false) ->
 (forall v, (q<=v<j)%nat -> flag (fst(s v)) PhysicalGuard.running=true) ->
 let st:=fst(s q) in let wb:=fst(s j) in
 ExMulDispatch.latched wb (wires u) (src1 st u) (src2 st u) (packet st u) /\
 ExAluIssue.fields wb (packet st u) (extra u).
Proof.
 intros L Q U F V R st wb.
 destruct (cert _ U) as (C&M&T&[l [I Y]]&A&B&P).
 destruct (unchanged _ _ _ _ _ _ _ _ _ _ L Q C M Y T
    ltac:(rewrite I;exact V) R) as (W0&W1&W2&W3&W4&W5&W6&W7&W8&W9).
 unfold ExMulDispatch.latched,ExAluIssue.fields,wb. rewrite W0,W1,W2,W3,W4,W5,W6,W7,W8,W9.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))) as [d H].
 pose proof (GprLastPath.timing _ _ _ _ (prefix _ _ _ _ (S q) L ltac:(lia)) (R q ltac:(lia))) as E.
 pose proof (eq_trans (ExMulIssue.select _ _ _ _ _ _ H Y ltac:(rewrite I;exact F)) (P st)) as D.
 split;[apply (ExMulDispatch.dispatch _ _ _ _ _ _ E C)|exact (ExAluIssue.sampled _ _ _ _ _ _ _ _ E C M D)].
 rewrite D. apply ExMulIssue.projection; [exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ A))|exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ B))].
Qed.
End NpcDeepLdIqFeed.
