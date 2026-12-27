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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage.

From Huma Require Import HumaDutPipelineLoadPaWire HumaDutStqStaResult HumaDutStqStaMode.
Module PipelineLoadPaMode.
Import NpcDeepLdIqLsuStage PipelineLoadPaWire.
Record path:=Row {a:link;b:link;c:link;e:link;f:link;g:link;u:link;out_pa:link}.
Definition row i:=nth (i-14)%nat [
 Row (L 95948 541 337) (L 95943 788 507) (L 95941 565 129) (L 95942 788 67) (L 90607 552 70) (L 95940 541 336) (L 90571 565 128) (L 288463 787 868);
 Row (L 95966 541 698) (L 95962 789 253) (L 95960 566 104) (L 95961 788 234) (L 91156 555 68) (L 95959 541 697) (L 91119 566 103) (L 287172 787 902);
 Row (L 95985 542 281) (L 95981 790 211) (L 95979 566 518) (L 95980 788 367) (L 91694 557 219) (L 95978 542 280) (L 91660 566 517) (L 286614 787 905);
 Row (L 96004 542 640) (L 96000 794 756) (L 95998 566 932) (L 95999 794 738) (L 92224 560 219) (L 95997 542 639) (L 92189 566 931) (L 285994 794 863)] (Row (L 95948 541 337) (L 95943 788 507) (L 95941 565 129) (L 95942 788 67) (L 90607 552 70) (L 95940 541 336) (L 90571 565 128) (L 288463 787 868)).
Definition offset i:=t (src (line1 i)) 86 45.
Definition virt st i:=pick st 32 (offset i).
Definition selected st i:=if StqStaMode.direct st then virt st i else word st (id (out_pa (row i))).
Definition direct:=L 93919 94 719.
Definition two p q r:=drives p 1 (la (op q) (op r)).
Lemma pins i:(14<=i<18)%nat -> let t:=row i in
 two (valid i) (a t) (b t) /\ two (b t) (c t) (e t) /\ two (c t) (f t) (g t) /\
 two (u t) (f t) direct /\ atwidth (a t) 1 /\ atwidth (b t) 1 /\ atwidth (c t) 1 /\
 atwidth (e t) 1 /\ atwidth (f t) 1 /\ atwidth (g t) 1 /\ atwidth direct 1 /\
 atwidth (out_pa t) 32 /\ proper 32 (offset i) /\
 drives (phys i) 32 (VExprCond (op (u t)) (tap_expr 32 (offset i)) (op (out_pa t))).
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma conjunction x y z:two x y z -> atwidth y 1 -> atwidth z 1 ->
 flag st (id x)=flag st (id y)&&flag st (id z).
Proof.
 intros L Y Z. exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ L
  (tap_bit _ _ H _ _ _ Y) (tap_bit _ _ H _ _ _ Z))).
Qed.
Lemma physical i:(14<=i<18)%nat -> flag st (id (valid i))=true ->
 word st (id (phys i))=selected st i.
Proof.
 intros I T. destruct (pins _ I) as (X&Y&Z&U&A&B&C&E&F&G&D&P&Q&R).
 rewrite (conjunction _ _ _ X A B),(conjunction _ _ _ Y C E),(conjunction _ _ _ Z F G) in T.
 rewrite !andb_true_iff in T. destruct T as [_ [[J _] _]].
 pose proof (logical _ _ H _ _ _ _ _ U (tap_bit _ _ H _ _ _ F) (tap_bit _ _ H _ _ _ D)) as W.
 assert (K:flag st (id direct)=StqStaMode.direct st).
 { rewrite <-(StqStaMode.effective_dut d st H). exact (StqStaResult.bare_eq d st H). }
 rewrite J,K in W. exact (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia)
   R W (Bus.good_tap _ _ H 32 (offset i) ltac:(lia) Q) (PhysicalPc.get _ _ H _ _ _ _ P)).
Qed.
End Net.
End PipelineLoadPaMode.
