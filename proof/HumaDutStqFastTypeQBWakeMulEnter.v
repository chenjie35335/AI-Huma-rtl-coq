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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutExMulPermit HumaDutExMulDispatch HumaDutExMulIssue.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutStqFastTypeQBHeldRegister.
From Huma Require Import HumaDutStqFastTypeQBWakePipe HumaDutStqFastTypeQBWakePlans.
From Huma Require Import HumaDutStqFastTypeQBWakePortAlu HumaDutStqFastTypeQBWakeEmit
 HumaDutStqFastTypeQBHeldDecode.
From Huma Require Import HumaDutStqFastTypeQBWakeClass.
From Huma Require Import HumaDutExMulEnable.

From Huma Require Import HumaDutArbKill HumaDutPipelineWakeMulMask HumaDutCsrPathRowLaunch HumaDutStqFastTypeQBHeldMaskPort.
From Huma Require Import HumaDutPc.
Module StqFastTypeQBWakeMulEnter.
Import ExMulEnable.
Lemma keep_live d st p : observed d st -> wired p -> word st (id (valid p)) = 1 ->
 (flag st 89879=false /\ (flag st 236994=true -> flag st (id (overlap p))=false)) -> flag st (id (en p)) = true.
Proof.
 intros H P V [F N]. destruct (flag st 236994) eqn:R;[|exact (ExMulEnable.enabled _ _ _ H P V F R)].
 specialize (N eq_refl). destruct P as (_ & _ & _ & W & O & _ & _ & _ & _ & _ & _ & K & L & G & A).
 pose proof (tap_bit _ _ H _ _ _ O) as Q. rewrite N in Q.
 pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as C. rewrite R in C.
 pose proof (logical _ _ H _ _ _ true false K C Q) as T.
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as B. rewrite F in B.
 pose proof (ArbKill.invert _ _ H 53168 288 67 _ _ ltac:(vm_compute;reflexivity) B) as J.
 pose proof (ArbKill.invert _ _ H _ _ _ _ false G T) as D.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ W)) as Y. rewrite V in Y.
 pose proof (logical _ _ H _ _ _ true true L Y J) as E.
 exact (ReadRoute.bit_value _ _ _ true (logical _ _ H _ _ _ true true A E D)).
Qed.

Definition enabled mid u:=flag mid 53563=false \/
 (flag mid 89879=false /\ PipelineWakeMulMask.good mid (StqFastTypeQBHeldMaskPort.deps u)).
Import StqFastTypeQBWakePlans StqFastTypeQBWakeClass.

Lemma issue0 st mid d :
 PrfEdge.timing st mid -> observed d mid -> flag st 7242=true ->
 flag st (CsrPathRowLaunch.emit 0)=true /\ flag st (StqFastTypeQBHeldMaskPort.fire 0)=true /\
 (enabled mid 0 ->
 flag mid 52738=true /\ word mid 236242=StqWrite.cut (word st 16304) 158 7 /\ word mid 236241=1).
Proof.
 intros T J Y. pose proof T as (a&_&H&_).
 assert (I:(0<6)%nat) by lia.
 destruct (StqFastTypeQBHeldFeedback.high _ _ H (L 7242 507 208) (matchbit 0) (mult 0)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y) as [M C].
 rewrite (ReadRoute.bit_value _ _ _ _ (StqFastTypeQBHeldDecode.decode _ _ _ 14 _ H (proj1 (circuit _ I)) ltac:(lia) (proj1 (pins _ I)))) in C.
 apply Z.eqb_eq in C.
 pose proof (StqFastTypeQBWakeEmit.receive _ _ _ H I M) as V.
 pose proof (proj2 (StqFastTypeQBWakePortAlu.received _ _ _ H I M)) as E.
 destruct (ExMulEnable.pushed _ _ _ T ExMulEnable.wired0 (conj V C)) as [F A].
 split;[exact V|]. split;[exact F|]. intro N. split.
 { destruct N as [N|[X G]].
   - destruct (ExMulPermit.no_flush _ _ J N) as [X W].
     exact (ExMulEnable.enabled _ _ _ J ExMulEnable.wired0 A X W).
   - refine (keep_live _ _ _ J ExMulEnable.wired0 A (conj X _)).
     intro B. pose proof (ArbKill.conflict _ _ J (Tap 236240 32 None 849 268) (L 52732 59 112) (L 52733 100 104)
       ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as Pin.
     pose proof (ReadRoute.bit_value _ _ _ _ Pin) as Gate. specialize (G B).
     change (Z.land (word mid 236240) (word mid 165934)=0) in G.
     change (pick mid 32 (Tap 236240 32 None 849 268)) with (word mid 236240) in Gate.
     rewrite G in Gate. exact Gate. }
 pose proof (StqFastTypeQBHeldRegister.latched _ _ _ _ _ _ T ExMulDispatch.checked0 ExMulIssue.chosen0
    (ExMulDispatch.dest ExMulDispatch.p0) 16304 184 158 ltac:(vm_compute;repeat split;auto;try discriminate)) as D.
 change (flag st (id (ExMulEnable.fire ExMulEnable.p0))=true) in F.
 change (word mid 236242=if flag st (id (ExMulEnable.fire ExMulEnable.p0)) then StqWrite.cut (word st 16304) 158 7 else word st 236242) in D.
 rewrite F in D. split;[exact D|].
 pose proof (StqFastTypeQBWakePipe.sampled _ _ _ _ _ _ 16304 (L 236241 849 269) T ExMulDispatch.checked0 ExMulIssue.chosen0
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;repeat split;auto;try discriminate) F) as K.
 exact (eq_trans K E).
Qed.
Lemma enter0 st mid d :
 PrfEdge.timing st mid -> observed d mid -> flag mid 53563=false -> flag st 7242=true ->
 flag mid 52738=true /\ word mid 236242=StqWrite.cut (word st 16304) 158 7 /\ word mid 236241=1.
Proof.
 intros T J N Y. exact (proj2 (proj2 (issue0 _ _ _ T J Y)) (or_introl N)).
Qed.

Lemma issue2 st mid d :
 PrfEdge.timing st mid -> observed d mid -> flag st 7258=true ->
 flag st (CsrPathRowLaunch.emit 2)=true /\ flag st (StqFastTypeQBHeldMaskPort.fire 2)=true /\
 (enabled mid 2 ->
 flag mid 52825=true /\ word mid 236764=StqWrite.cut (word st 16623) 158 7 /\ word mid 236763=1).
Proof.
 intros T J Y. pose proof T as (a&_&H&_).
 assert (I:(2<6)%nat) by lia.
 destruct (StqFastTypeQBHeldFeedback.high _ _ H (L 7258 507 279) (matchbit 2) (mult 2)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y) as [M C].
 rewrite (ReadRoute.bit_value _ _ _ _ (StqFastTypeQBHeldDecode.decode _ _ _ 14 _ H (proj1 (circuit _ I)) ltac:(lia) (proj1 (pins _ I)))) in C.
 apply Z.eqb_eq in C.
 pose proof (StqFastTypeQBWakeEmit.receive _ _ _ H I M) as V.
 pose proof (proj2 (StqFastTypeQBWakePortAlu.received _ _ _ H I M)) as E.
 destruct (ExMulEnable.pushed _ _ _ T ExMulEnable.wired2 (conj V C)) as [F A].
 split;[exact V|]. split;[exact F|]. intro N. split.
 { destruct N as [N|[X G]].
   - destruct (ExMulPermit.no_flush _ _ J N) as [X W].
     exact (ExMulEnable.enabled _ _ _ J ExMulEnable.wired2 A X W).
   - refine (keep_live _ _ _ J ExMulEnable.wired2 A (conj X _)).
     intro B. pose proof (ArbKill.conflict _ _ J (Tap 236762 32 None 849 790) (L 52819 59 117) (L 52820 100 109)
       ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as Pin.
     pose proof (ReadRoute.bit_value _ _ _ _ Pin) as Gate. specialize (G B).
     change (Z.land (word mid 236762) (word mid 165934)=0) in G.
     change (pick mid 32 (Tap 236762 32 None 849 790)) with (word mid 236762) in Gate.
     rewrite G in Gate. exact Gate. }
 pose proof (StqFastTypeQBHeldRegister.latched _ _ _ _ _ _ T ExMulDispatch.checked2 ExMulIssue.chosen2
    (ExMulDispatch.dest ExMulDispatch.p2) 16623 184 158 ltac:(vm_compute;repeat split;auto;try discriminate)) as D.
 change (flag st (id (ExMulEnable.fire ExMulEnable.p2))=true) in F.
 change (word mid 236764=if flag st (id (ExMulEnable.fire ExMulEnable.p2)) then StqWrite.cut (word st 16623) 158 7 else word st 236764) in D.
 rewrite F in D. split;[exact D|].
 pose proof (StqFastTypeQBWakePipe.sampled _ _ _ _ _ _ 16623 (L 236763 849 791) T ExMulDispatch.checked2 ExMulIssue.chosen2
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;repeat split;auto;try discriminate) F) as K.
 exact (eq_trans K E).
Qed.
Lemma enter2 st mid d :
 PrfEdge.timing st mid -> observed d mid -> flag mid 53563=false -> flag st 7258=true ->
 flag mid 52825=true /\ word mid 236764=StqWrite.cut (word st 16623) 158 7 /\ word mid 236763=1.
Proof.
 intros T J N Y. exact (proj2 (proj2 (issue2 _ _ _ T J Y)) (or_introl N)).
Qed.
End StqFastTypeQBWakeMulEnter.
