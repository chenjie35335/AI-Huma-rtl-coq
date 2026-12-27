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

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
From Huma Require Import HumaDutPack HumaDutGuard HumaDutPipelineDataCompare HumaDutPipelineDataForm HumaDutWalkNextBarePhase HumaDutPtwNext HumaDutPc.
Module PipelineDataMatch.
Import Select NpcBankCheck HumaNative PipelineDataCompare.
Local Opaque PipelineDataCompare.request PipelineDataCompare.bundle.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma ne k p n e f x y :
  row_at cells p n = Some (assignment k 1 (VExprBinOp VBinNEq e f)) ->
  good d st 10 e x -> good d st 10 f y -> flag st k=false -> x=y.
Proof.
  intros T [X A] [Y C].
  assert (B:PhysicalGuard.read d st k (negb (x=?y))).
  { apply (compute _ _ H _ _ _ _ _ _ T).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb ((x mod 2^10) =? (y mod 2^10)))))) =
      NativeStore.value 1 (Z.b2z (negb (x =? y)))).
    rewrite (Z.mod_small _ _ X), (Z.mod_small _ _ Y). destruct (_=?_);reflexivity. }
  rewrite (ReadRoute.bit_value _ _ _ _ B),negb_false_iff. apply Z.eqb_eq.
Qed.
Lemma level_zero q l : drives l 1 (level q) -> atwidth (tagbit q) 1 ->
 PipelineDataForm.depth st q=0 -> flag st (id l)=true.
Proof.
 intros A B Z.
 assert (E:PhysicalGuard.read d st (id l) true).
 { apply (compute _ _ H _ _ _ _ _ _ A).
   pose proof (tap_bit _ _ H _ _ _ B) as T.
   assert (R:flag st (id(tagbit q))=false).
   { unfold flag. change ((word st (NpcDeepStaTlbRows.tag q-2)=?1)=false).
     replace (NpcDeepStaTlbRows.tag q-2) with (NpcDeepStaTlbRows.tag q+(-2)) by lia.
     unfold PipelineDataForm.depth in Z. rewrite Z. reflexivity. }
   unfold ev,level,Select.sign,NativeStore.join,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read in T. rewrite R in T. rewrite T. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ E).
Qed.
Definition va i:=pick st 20 (NpcDeepStaTlbSource.vpn (NpcDeepStaTlbSource.port i)).
Lemma rhs i off:(i<7)%nat -> 0<=off<=10 ->
 proper 10 (field_r i off) /\ pick st 10 (field_r i off)=StqWrite.cut (va i) off 10.
Proof.
 intros I O. do 7 (destruct i;[split;[split;[vm_compute;auto|cbn [field_r NpcDeepStaTlbSource.port nth NpcDeepStaTlbSource.vpn ReadZero.t Bus.offset size];lia]|symmetry;apply WalkPhase.nested;lia]|]);lia.
Qed.
End Run.
End PipelineDataMatch.
