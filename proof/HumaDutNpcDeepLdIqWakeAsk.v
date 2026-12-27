From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutGprPermitPins HumaDutLoadCore
 HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutSelect.

From Huma Require Import HumaDutGprPermitPins HumaDutStqFastTypeQBWakePort HumaDutNpcDeepLdIqWakePins HumaDutNpcDeepLdIqWakeBus HumaDutNpcDeepLdIqWakeMask HumaDutGprOpIqRoute.
Module NpcDeepLdIqWakeAsk.
Import NpcDeepLdIqWakePins NpcDeepLdIqWakeBus NpcDeepLdIqWakeMask.
Section Lane.
Variable b:bool.
Definition src l:=nth (pins b l) [(pt 223884 650 956);(pt 223918 650 957);(pt 223953 650 958);(pt 223987 650 959);(pt 224021 650 960);(pt 224055 650 961);(pt 224090 650 962);(pt 223884 650 956);(pt 223918 650 957);(pt 223953 650 958);(pt 223987 650 959);(pt 224021 650 960);(pt 224055 650 961);(pt 224090 650 962)] (pt 0 0 0).
Definition test l:=nth (pins b l) [(pt 17123 651 678);(pt 17136 657 3);(pt 17148 662 6);(pt 17161 667 8);(pt 17173 672 10);(pt 17187 678 1);(pt 17200 678 7);(pt 17127 651 680);(pt 17140 657 5);(pt 17153 662 8);(pt 17165 667 10);(pt 17178 672 12);(pt 17191 678 3);(pt 17204 678 9)] (pt 0 0 0).
Definition mark l:=nth (pins b l) [(pt 17124 651 679);(pt 17137 657 4);(pt 17149 662 7);(pt 17162 667 9);(pt 17174 672 11);(pt 17188 678 2);(pt 17201 678 8);(pt 17129 651 681);(pt 17141 657 6);(pt 17154 662 9);(pt 17166 667 11);(pt 17179 672 13);(pt 17192 678 4);(pt 17205 678 10)] (pt 0 0 0).
Definition inv l:=nth (pins b l) [(pt 17125 743 812);(pt 17138 743 815);(pt 17150 743 882);(pt 17163 743 885);(pt 17176 743 888);(pt 17189 743 891);(pt 17202 743 894);(pt 17130 743 813);(pt 17142 743 816);(pt 17155 743 883);(pt 17167 743 886);(pt 17180 743 889);(pt 17193 743 892);(pt 17206 743 895)] (pt 0 0 0).
Definition valid:=if b then 127 else 128.
Definition busy:=if b then 124 else 125.
Definition tagoff:=if b then 147 else 154.
Definition slice l i n:=tap_expr n (ReadZero.t (src l) 168 i).
Definition check f l:=
 GprPermitFast.shape_b f (src l) 168 &&
 StqFastTypeQBDMask.drives_b f (test l) 1 (la (slice l valid 1) (slice l busy 1)) &&
 StqFastTypeQBDMask.drives_b f (mark l) 1 (access (slice l tagoff 7)) &&
 StqFastTypeQBDMask.drives_b f (inv l) 1 (VExprUniOp VUniNot (op (mark l))) &&
 StqFastTypeQBDMask.drives_b f (request b l) 1 (la (op (test l)) (op (inv l))).
End Lane.
Lemma spec b : let f:=WbRobMask.cache [650;651;657;662;667;672;678;743;744]%nat in
 forallb (check b f) (seq 0 7)=true.
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma port b l : (l<7)%nat -> id (src b l)=GprOpIqRoute.port l.
Proof. do 7 (destruct l;[destruct b;reflexivity|]);lia. Qed.
Lemma ask b d st l : observed d st -> (l<7)%nat -> flag st (id (request b l))=false ->
 let z:=word st (id (src b l)) in
 Z.testbit z (valid b)=true -> Z.testbit z (busy b)=false \/ awakened st (StqWrite.cut z (tagoff b) 7)=true.
Proof.
 intros H L0 N z. pose proof (proj1 (forallb_forall _ _) (spec b) _ (proj2 (in_seq 7 0 l) ltac:(lia))) as P.
 unfold check in P. apply andb_true_iff in P as [P E]. apply andb_true_iff in P as [P D].
 apply andb_true_iff in P as [P C]. apply andb_true_iff in P as [A B].
 apply GprPositiveMask.width in A. apply StqFastTypeQBDMask.drives_ok in B,C,D,E.
 assert (S:0<=valid b<168 /\ 0<=busy b<168 /\ 0<=tagoff b /\ tagoff b+7<=168) by (unfold valid,busy,tagoff;destruct b;lia).
 assert (G:forall i n,0<=i -> 0<n -> i+n<=168 ->
   Select.good d st n (slice b l i n) (StqWrite.cut z i n)).
 { intros i n I W Q. apply (good_tap _ _ H n (ReadZero.t (src b l) 168 i) W).
   split;[exact A|]. change (0<=i /\ i+n<=168 /\ 168<2^32);lia. }
 assert (R:forall i,0<=i<168 -> ev d st (slice b l i 1)=value 1 (Z.b2z (Z.testbit z i))).
 { intros i I. destruct (G i 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [X Y].
   rewrite Y,<-Reclaim.extract by lia. unfold StqWrite.cut in X |- *.
   destruct (ReadZero.bool1 _ X) as [q V]. rewrite V. destruct q;reflexivity. }
 pose proof (ReadZero.logical _ _ H _ _ _ _ _ B (R (valid b) ltac:(lia)) (R (busy b) ltac:(lia))) as Z0.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ C))) as V.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ E Z0 V) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),(StqFastTypeQBWakePort.read _ _ _ _ _ H C (G (tagoff b) 7 ltac:(lia) ltac:(lia) ltac:(lia))) in N.
 intro T. rewrite T,andb_true_l,andb_false_iff,negb_false_iff in N. exact N.
Qed.

End NpcDeepLdIqWakeAsk.
