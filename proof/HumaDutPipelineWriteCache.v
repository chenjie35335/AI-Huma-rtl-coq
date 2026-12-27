From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadMux HumaDutExLoadResponse.
From Huma Require Import HumaDutExMulCapture HumaDutCapture.
From Huma Require Import HumaDutMatchDecodeBus HumaDutRobFlags.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineWriteBus.
Module PipelineWriteCache.
Import PipelineWriteBus.
Definition held:=L 271426 874 174.
Definition live (i:nat):=match i with
 | 14%nat=>L 177367 128 2 | 15%nat=>L 177369 128 3
 | 16%nat=>L 177372 128 4 | _=>L 177374 128 6 end.
Definition reply (i:nat):=match i with
 | 14%nat=>L 193206 120 142 | 15%nat=>L 193212 120 146
 | 16%nat=>L 193219 120 150 | _=>L 193226 120 154 end.
Definition slot (i:nat):=L (271499+(Z.of_nat i-14)) 874 (247+(i-14))%nat.
Definition hit (i:nat):=match i with
 | 14%nat=>L 184888 117 19 | 15%nat=>L 184954 117 20
 | 16%nat=>L 185020 117 21 | _=>L 185088 117 22 end.
Definition pair (i:nat):=match i with
 | 14%nat=>(L 193203 120 140,L 177366 122 773)
 | 15%nat=>(L 193209 120 144,L 177368 122 843)
 | 16%nat=>(L 193216 120 148,L 177371 122 913)
 | _=>(L 193222 120 152,L 177373 122 920) end.
Definition slice1 b i:= t b 4 (Z.of_nat i-14).
Definition old (i:nat):=L (271417+(Z.of_nat i-14)) 874 (165+(i-14))%nat.
Definition path i:=
 let v:=fst (pair i) in let f:=snd (pair i) in
 drives (live i) 1 (la (tap_expr 1 (slice1 bus i)) (op f)) /\ proper 1 (slice1 bus i) /\
 atwidth f 1 /\ ArbBus.field wires (Z.of_nat i-14) 1=Some (Some (direct v 1)) /\
 drives v 1 (VExprBinOp VBinLOr (op (hit i)) (tap_expr 1 (slice1 held i))) /\
 atwidth (hit i) 1 /\ proper 1 (slice1 held i) /\ atwidth (slot i) 32 /\ atwidth (old i) 32 /\
 drives (reply i) 32 (VExprCond (op (hit i)) (op (slot i)) (op (old i))).
Lemma check i:(14<=i<18)%nat -> path i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma empty init env s j:
 DutTrace.legal init env s (S j) -> word (fst(s(S j))) (id held)=0.
Proof.
 intros L. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (X:Capture.ff 4 (direct held 4) (direct (ReadZero.L 280583 128 5) 4))
  by (vm_compute;repeat constructor;discriminate).
 rewrite (Capture.capture _ _ _ H U _ _ _ X : word (fst(s(S j))) (id held)=word (fst(s j)) 280583).
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a [J R]].
 pose proof (proj2 (exact4 _ _ J)) as B.
 destruct (PhysicalPc.get _ _ J _ _ _ _ (width_of _ _ _ (proj1 (proj2 (proj2 layout))))) as [T E].
 rewrite B in E,T.
 assert (M:drives (ReadZero.L 280583 128 5) 4 (keep 4 (op spare))) by (vm_compute;reflexivity).
 apply (ExLoadMux.write _ _ J _ _ _ (width_of _ _ _ M)).
 pose proof (masked_value _ _ J _ _ _ _ _ M ltac:(lia) T R E) as Q.
 destruct (MatchDecodeBus.powered (env j));exact Q.
Qed.
Lemma selected a st i: observed a st -> (14<=i<18)%nat -> word st (id held)=0 ->
 flag st (id (live i))=true -> flag st (id (hit i))=true /\ word st (id (reply i))=word st (id (slot i)).
Proof.
 intros H I U F. destruct (check _ I) as (L&A&B&C&D&E&G&M&N&P).
 pose proof (RobFlags.bit_at _ _ H _ A) as T.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ L T (tap_bit _ _ H _ _ _ B))) in F.
 apply andb_prop in F as [Y _].
 pose proof (ArbBus.slice _ _ wires (Z.of_nat i-14) 1 _ H (proj1 layout) ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat i-14+1<=4);lia) C) as K.
 unfold StqWrite.cut in K.
 change (bitSlice (word st (id bus)) (Z.of_nat i-14) (Z.of_nat i-14+1)=?1=true) in Y.
 rewrite (proj1 (exact4 _ _ H)),K in Y.
 change (flag st (id (fst (pair i)))=true) in Y.
 pose proof (RobFlags.bit_at _ _ H _ G) as W.
 assert (J:pick st 1 (slice1 held i)=0).
 { change (bitSlice (word st (id held)) (Z.of_nat i-14) (Z.of_nat i-14+1)=0).
   rewrite U,bitSlice_alt by lia. unfold bitSlice'.
   rewrite Z.div_0_l,Z.mod_0_l by (apply Z.pow_nonzero;lia). reflexivity. }
 rewrite J in W.
 pose proof (tap_bit _ _ H _ _ _ E) as V.
 assert (R: PhysicalGuard.read a st (id (fst (pair i))) (flag st (id (hit i)))).
 { apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast,op,node in *. cbn [evalExpr] in *. rewrite V,W.
   destruct (flag st (id (hit i)));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ R) in Y. split;[exact Y|].
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) P V
  (PhysicalPc.get _ _ H _ _ _ _ M) (PhysicalPc.get _ _ H _ _ _ _ N)),Y. reflexivity.
Qed.
End PipelineWriteCache.
