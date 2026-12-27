From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots HumaDutCapture HumaDutCapture0.
Import Frame Bus Capture.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadFetch.
From Huma Require Import HumaDutFetchLine.

From Huma Require Import HumaDutSequential HumaDutStqDataVersion.

From Huma Require Import HumaDutArithmetic HumaDutExAlu.
From Huma Require Import HumaDutRs1Rows HumaDutRs1Decode HumaDutRead HumaDutStqDataVersion
 HumaDutReadZero.
From Huma Require Import HumaDutPipelineRegisterDecode HumaDutRs2Rows HumaDutAddMove.
Module PipelineRegisterReference.
Import Sequential.
Definition version st k i x (b:bool):=
 if b then StqDataVersion.rs2 st k i x else AddMove.version st k i x.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let prev:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Let x:=fetch env s k i.
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) prev i.
Hypothesis C:Arithmetic.normal env s k i.
Theorem operands c : ExAlu.encoding x c -> forall b:bool,
 word st (if b then 215215 else 215200)=StqDataVersion.fetch s (version prev k i x b).
Proof.
 intros Enc b.
 pose proof (Arithmetic.active _ _ _ _ L E) as A.
 destruct (Arithmetic.facts _ _ _ _ L E C) as (_ & Acc & M & _).
 pose proof (LoadFetch.fetch _ _ _ _ L A) as F. rewrite Acc in F.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 rewrite (FetchLine.previous _ _ _ _ _ L I),(instruction _ _ _ _ _ P I) in F.
 fold st i x in F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (Enc0: ExAlu.encoding (word st 209152) c) by (rewrite F;exact Enc).
 destruct (PipelineRegisterDecode.both _ _ _ H Enc0) as [Use Use2].
 destruct (PipelineRegisterDecode.used _ _ H A Acc Use2) as [U2 R2]. fold st in R2. rewrite F in R2.
 destruct (Rs1Decode.selects _ _ H A Acc Use) as [U R]. fold st in R. rewrite F in R.
 destruct (DutRead.read_pair _ _ _ _ L) as (Addr & Addr2 & Data & Data2).
 pose proof (Capture.previous _ _ _ _ _ _ i L instruction_ff) as J.
 specialize (M (or_intror Acc)). pose proof (eq_trans J (eq_trans M (instruction _ _ _ _ _ P I))) as J1. clear J. rename J1 into J.
 fold st i in Addr,Addr2,Data,Data2. fold st i x in J. rewrite J in Addr,Addr2,Data,Data2.
 destruct b.
 - rewrite (Rs2Rows.read d st _ _ H Addr2 R2 U2 Data2).
   + unfold version,StqDataVersion.rs2. cbv zeta. destruct (bitSlice x 20 25 =? 0) eqn:Z.
     * apply Z.eqb_eq in Z. rewrite Z. exact (ReadZero.zero_after _ _ _ _ L i I).
     * apply Z.eqb_neq in Z. apply (StqDataVersion.at_slot _ _ _ _ _ _ L (proj1 (proj2 E)) I).
       pose proof (proj1 Addr2). lia.
   + intro Q. rewrite Q. exact (ReadZero.zero_after _ _ _ _ L i I).
 - cbn [version].
 rewrite (Rs1Rows.read d st _ _ _ _ H Addr Addr2 R U Data Data2).
 + unfold AddMove.version. cbv zeta. destruct (bitSlice x 15 20 =? 0) eqn:Z.
   * apply Z.eqb_eq in Z. rewrite Z. exact (ReadZero.zero_after _ _ _ _ L i I).
   * apply Z.eqb_neq in Z. apply (StqDataVersion.at_slot _ _ _ _ _ _ L (proj1 (proj2 E)) I).
     pose proof (proj1 Addr). lia.
 + intro Q. rewrite Q. exact (ReadZero.zero_after _ _ _ _ L i I).
 + intro Q. now rewrite Q.
Qed.
End Trace.
End PipelineRegisterReference.
