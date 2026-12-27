From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutStqFastTypeQBDReady.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutStqFastTypeQBDTag.

From Huma Require Import HumaDutStqFastTypeQBWakeCompact.
From Huma Require Import HumaDutStqFastTypeQBWakeDemand.
From Huma Require Import HumaDutCsrPathIqRs1 HumaDutCsrPathIqEnRoute.
Module NpcDeepLdIqWakeRules.
Import StqFastTypeQBWakeDemand.
Definition first:=[R (L 222690 570 599) (L 235524 848 883) (L 222689 568 482) (L 222688 564 1085) (L 222686 17 215) (L 222687 551 201) (L 220685 541 108) (L 235527 848 886) None;
R (L 222714 570 602) (L 235559 848 918) (L 222713 568 485) (L 222712 565 5) (L 222709 17 218) (L 222711 551 207) (L 220939 541 111) (L 235562 848 921) (Some (L 222703 107 165));
R (L 222748 570 605) (L 235594 848 953) (L 222746 568 488) (L 222745 565 11) (L 222743 17 221) (L 222744 551 213) (L 221194 541 114) (L 235597 848 956) (Some (L 222735 114 7));
R (L 222790 570 608) (L 235629 848 988) (L 222789 568 491) (L 222788 565 17) (L 222786 17 224) (L 222787 551 219) (L 221449 541 117) (L 235632 848 991) (Some (L 222778 117 623));
R (L 222845 570 611) (L 235664 848 1023) (L 222844 568 494) (L 222842 565 23) (L 222840 17 227) (L 222841 551 225) (L 221702 541 120) (L 235667 848 1026) (Some (L 222832 120 359));
R (L 222909 570 614) (L 235699 848 1058) (L 222908 568 497) (L 222907 565 29) (L 222905 17 230) (L 222906 551 231) (L 221956 541 123) (L 235702 848 1061) (Some (L 222896 123 651));
R (L 222982 570 617) (L 235734 848 1093) (L 222981 568 500) (L 222980 565 35) (L 222978 17 233) (L 222979 551 237) (L 222212 541 126) (L 235737 848 1096) (Some (L 222970 129 105));
R (L 223066 570 620) (L 235769 848 1128) (L 223064 568 503) (L 223063 565 41) (L 223061 17 236) (L 223062 551 243) (L 222467 541 129) (L 235772 848 1131) (Some (L 223053 130 539))].
Definition entry (b:bool) i:=if b then StqFastTypeQBWakeDemand.entry i else nth i first (R z z z z z z z z None).
Definition blocked (b:bool) i:=if b then StqFastTypeQBWakeCompact.busy i else nth i [222690;222714;222748;222790;222845;222909;222982;223066] 0.
Definition source (b:bool) i:=if b then StqFastTypeQBDTag.operand i else CsrPathIqRs1.ren i.
Definition used (b:bool) i:=if b then CsrPathIqEnRoute.lo i else CsrPathIqEnRoute.hi i.
Lemma pins b i : (i<8)%nat -> let x:=entry b i in
 id (result x)=blocked b i /\ id (src2 x)=id (used b i) /\
 id (key_ x)=source b i /\
 atwidth (src2 x) 1 /\ atwidth (pulse x) 1 /\ atwidth (key_ x) 7 /\
 (match raw x with Some l=>atwidth l 1 | None=>True end) /\
 drives (asked x) 1 (sample (key_ x)) /\
 drives (inv x) 1 (VExprUniOp VUniNot (op (pulse x))) /\
 drives (core x) 1 (la (op (asked x)) (op (inv x))) /\
 drives (any_ x) 1 (VExprBinOp VBinLOr (op (core x)) (line_ x)) /\
 drives (result x) 1 (la (op (src2 x)) (op (any_ x))).
Proof.
 intro I. destruct b.
 - pose proof (StqFastTypeQBWakeDemand.pins _ I) as (A&B&V).
   split;[exact A|]. split;[|exact V]. do 8 (destruct i;[reflexivity|]);lia.
 - do 8 (destruct i;[vm_compute;repeat split|]);lia.
Qed.

Lemma enabled d st u b : observed d st -> (b<8)%nat ->
 let x:=entry u b in flag st (id (src2 x))=true ->
 flag st (blocked u b)=false ->
 old st x=false /\ (asleep st (word st (source u b))=false \/ flag st (id (pulse x))=true).
Proof.
 intros H I x U Y.
 destruct (pins u _ I) as (R&_&E&A&P&V&W&D&B&C&J&G).
 fold x in R,E,A,P,V,W,D,B,C,J,G.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ P)) as L0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) L0) as M.
 assert (O:ev d st (line_ x)=value 1 (Z.b2z (old st x))).
 { unfold line_,old. destruct (raw x) as [r|];[exact (tap_bit _ _ H _ _ _ W)|reflexivity]. }
 assert (S0:PhysicalGuard.read d st (id (any_ x))
              ((flag st (id (asked x)) && negb (flag st (id (pulse x)))) || old st x)).
 { apply (compute _ _ H _ _ _ _ _ _ J).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr]. unfold ev in O. unfold PhysicalGuard.read in M.
   rewrite M,O. destruct (flag st (id (asked x)) && negb (flag st (id (pulse x)))),(old st x);reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ G (tap_bit _ _ H _ _ _ A) S0) as F.
 rewrite <-R,(ReadRoute.bit_value _ _ _ _ F),U,andb_true_l,orb_false_iff,andb_false_iff,negb_false_iff in Y.
 rewrite (table _ _ _ _ H V D),E in Y. tauto.
Qed.

End NpcDeepLdIqWakeRules.
