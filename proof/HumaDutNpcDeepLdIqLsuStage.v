From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid HumaDutCapture.
Module NpcDeepLdIqLsuStage.
Import ExLoadMux NpcDeepLdIqLsuHasData NpcDeepLdIqLsuValid.
Record path1:=R { src:link; extra:link; held:link; loc:link; latch:link; fault:link; need:link; hit:link; resp:link; nxt:link; code:link }.
Definition line1 (i:nat):=match i with
 |14%nat=>R (L 282340 539 857) (L 114335 541 471) (L 245569 855 718) (L 282286 792 901) (L 245572 855 721)
 (L 95949 791 189) (L 95948 541 337) (L 95943 788 507) (L 95945 788 508) (L 95956 791 190) (L 95957 792 298)
 |15%nat=>R (L 282322 539 858) (L 114348 542 57) (L 245580 855 729) (L 282282 793 116) (L 245583 855 732)
 (L 95967 791 523) (L 95966 541 698) (L 95962 789 253) (L 95964 789 254) (L 95975 791 524) (L 95976 792 503)
 |16%nat=>R (L 282306 539 859) (L 114363 542 415) (L 245591 855 740) (L 282278 793 311) (L 245594 855 743)
 (L 95986 791 849) (L 95985 542 281) (L 95981 790 211) (L 95983 790 212) (L 95993 791 850) (L 95994 792 636)
 |_=>R (L 282287 539 860) (L 114378 542 774) (L 245602 855 751) (L 282274 795 8) (L 245605 855 754)
 (L 96005 794 809) (L 96004 542 640) (L 96000 794 756) (L 96002 794 757) (L 96012 794 810) (L 96013 794 861)
 end.
Definition entry r:=t (src r) 86 77.
Definition v r:=t (src r) 86 85.
Definition ask r:=t (src r) 86 83.
Definition layout1 i:=
 let y:=line i in let r:=line1 i in
 Capture.ff 6 (direct (held r) 6) (entry r) /\
 Capture.ff 2 (direct (latch r) 2) (direct (loc r) 2) /\
 Capture.ff 1 (direct (act y) 1) (direct (enabled y) 1) /\
 id (latch r)=status i /\
 proper 1 (v r) /\ proper 1 (ask r) /\ atwidth (extra r) 1 /\ atwidth (hit r) 1 /\ atwidth (resp r) 1 /\
 drives (enabled y) 1 (la (tap_expr 1 (v r)) (op (extra r))) /\
 drives (need r) 1 (la (tap_expr 1 (v r)) (tap_expr 1 (ask r))) /\
 drives (fault r) 1 (la (op (need r)) (op (resp r))) /\
 drives (nxt r) 2 (VExprCond (op (resp r)) (RV.lit 2 2) (RV.lit 2 1)) /\
 drives (code r) 2 (VExprCond (op (hit r)) (RV.lit 2 0) (op (nxt r))) /\
 drives (loc r) 2 (VExprCond (tap_expr 1 (ask r)) (op (code r)) (RV.lit 2 0)).
Lemma verified i:(14<=i<18)%nat -> layout1 i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma registers init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 let y:=line i in let r:=line1 i in let st:=fst(s j) in let aft:=fst(s(S j)) in
 word aft (id (held r))=pick st 6 (entry r) /\ word aft (status i)=word st (id (loc r)) /\
 flag aft (id (act y))=flag st (id (enabled y)).
Proof.
 intros L I y r st aft. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (verified i I) as (X&Y&Z&N&_). rewrite <-N.
 split;[exact (Capture.capture _ _ _ H U _ _ _ X)|].
 split;[exact (Capture.capture _ _ _ H U _ _ _ Y)|].
 unfold flag. apply f_equal2;[exact (Capture.capture _ _ _ H U _ _ _ Z)|reflexivity].
Qed.
End NpcDeepLdIqLsuStage.
