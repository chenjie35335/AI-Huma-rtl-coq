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
From Huma Require Import HumaDutStqFastTypeQBHeldUnit1 HumaDutStqFastTypeQBHeldUnit3
 HumaDutNpcDeepLdIqFeed HumaDutNpcDeepLdIqSplit.
Module PipelineDivideFeed.
Import WbRobRetained ExMulMask ExMulDispatch NpcDeepLdIqCarry NpcDeepLdIqFeed.
Definition more1 := ExAluIssue.Extra (L 236720 849 748) (L 236715 849 743) (L 236727 849 755) (L 236725 849 753) (L 236705 849 733).
Definition more3 := ExAluIssue.Extra (L 236836 849 864) (L 236831 849 859) (L 236843 849 871) (L 236841 849 869) (L 236821 849 849).
Definition lane (u:nat):=match u with
 | 1%nat => (StqFastTypeQBHeldUnit1.path,more1,StqFastTypeQBHeldUnit1.old,StqFastTypeQBHeldUnit1.fresh)
 | _ => (StqFastTypeQBHeldUnit3.path,more3,StqFastTypeQBHeldUnit3.old,StqFastTypeQBHeldUnit3.fresh) end.
Definition wires u:=fst(fst(fst(lane u))).
Definition extra u:=snd(fst(fst(lane u))).
Definition prev u:=snd(fst(lane u)).
Definition incoming u:=snd(lane u).
Definition high u:=match incoming u with Cat q _=>q|q=>q end.
Lemma cert u: (u=1%nat \/ u=3%nat) ->
 ExMulDispatch.checked (wires u) /\ ExAluIssue.valid (wires u) (extra u) /\
 pins (prev u) (wires u) (extra u) /\
 (exists l, id l=NpcDeepLdIqSplit.slow_fire u /\ ExMulIssue.chosen (pack (wires u)) l (incoming u) (prev u)) /\
 atwidth (left u) 32 /\ atwidth (right u) 32 /\
 forall st,data st (incoming u)=ExMulIssue.packet257 (data st (high u)) (src1 st u) (src2 st u) (packet st u).
Proof.
 intro U. destruct (NpcDeepLdIqFeed.cert u ltac:(lia)) as (_&_&_&_&A&B&_).
 destruct U as [->| ->].
 - destruct StqFastTypeQBHeldUnit1.wired as (_&_&_&C&D&_).
   refine (conj C (conj _ (conj _ (conj (ex_intro _ (L 52792 509 756) (conj eq_refl D)) _)))).
   + vm_compute;repeat constructor;discriminate.
   + clear; vm_compute;repeat split;first [left;discriminate|right;auto].
   + split;[exact A|split;[exact B|reflexivity]].
 - destruct StqFastTypeQBHeldUnit3.wired as (_&_&_&C&D&_).
   refine (conj C (conj _ (conj _ (conj (ex_intro _ (L 52864 510 78) (conj eq_refl D)) _)))).
   + vm_compute;repeat constructor;discriminate.
   + clear; vm_compute;repeat split;first [left;discriminate|right;auto].
   + split;[exact A|split;[exact B|reflexivity]].
Qed.
Lemma fields init env s j q u :
 DutTrace.legal init env s j -> (0<q<j)%nat -> (u=1%nat \/ u=3%nat) -> flag (fst(s q)) (NpcDeepLdIqSplit.slow_fire u)=true ->
 (forall v, (q<v<j)%nat -> flag (fst(s v)) (NpcDeepLdIqSplit.slow_fire u)=false) ->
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
End PipelineDivideFeed.
