From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutInput.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.
From Huma Require Import HumaDutRobFlags HumaDutReclaim.

From Huma Require Import HumaDutPipelineFillMux HumaDutStqWrite.
Import PipelineFillMux.
Module PipelineFillLine.
Lemma read init env s j:DutTrace.legal init env s j ->
 let st:=fst(s j) in 0<=head st<8 /\ word st 185709=word st (271379+head st).
Proof.
 intro L. cbv zeta. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A K]]].
 assert (R:routed d (fst(s j))).
 { intros f p n U. unfold input_at in U.
   destruct (row_at inputs p n) as [[z w b a e]|] eqn:E; [|contradiction].
   destruct a; [contradiction|]. change (z=f) in U. subst f.
   destruct (K _ _ _ E) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ E) V). }
 destruct (PipelineFillMux.read _ _ H R) as [Q E]. split;[exact Q|].
 set (q:=head (fst(s j))) in *.
 pose proof (proj1 (ArbBus.evaluate _ _ _ H registers)) as B. rewrite total in B.
 assert (X:0<=start q /\ start q+26<=208) by (unfold start;lia).
 pose proof (ArbBus.slice _ _ array (start q) 26 (Some (direct (row26 q) 26)) H registers (proj1 X) ltac:(lia)
   ltac:(rewrite total;lia) (indexed _ Q)) as U.
 rewrite E. unfold entry. rewrite (Z.mod_small _ _ B),Z.shiftr_div_pow2 by lia.
 unfold StqWrite.cut in U. rewrite bitSlice_alt in U by lia. unfold bitSlice' in U.
 replace (start q+26-start q) with 26 in U by lia. exact U.
Qed.
Definition dst i:=p (nth (Z.to_nat i) [285693;285689;285685;285680;285676;285672;285667;285663] 0) 464 (1091-i).
Definition src i:=p (nth (Z.to_nat i) [295581;295574;295567;295560;295552;295544;295534;295526] 0) 461 (184-i).
Definition alloc i:=t (p 186007 461 176) 8 i.
Lemma data i:0<=i<8 ->
 Capture.ff 26 (direct (row26 i) 26) (direct (dst i) 26) /\
 drives (dst i) 26 (VExprCond (tap_expr 1 (alloc i)) (op (src i)) (op (row26 i))) /\
 proper 1 (alloc i) /\ atwidth (src i) 26 /\ atwidth (row26 i) 26.
Proof.
 intros Q. assert (K:i=Z.of_nat (Z.to_nat i)) by lia.
 rewrite K. remember (Z.to_nat i) as l. do 8 (destruct l;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma stable init env s j i:DutTrace.legal init env s (S j) -> 0<=i<8 ->
 Z.testbit (word (fst(s j)) 186007) i=false ->
 word (fst(s(S j))) (271379+i)=word (fst(s j)) (271379+i).
Proof.
 intros L I Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (data _ I) as (F&D&P&A&B).
 pose proof (Capture.capture _ _ _ H U _ _ _ F) as E.
 change (word (fst(s(S j))) (271379+i)=word (fst(s j)) (id (dst i))) in E.
 assert (Y:(pick (fst(s j)) 1 (alloc i)=?1)=false) by (rewrite <-Reclaim.extract in Q by lia;exact Q).
 rewrite (ExLoadResponse.conditional _ _ H _ 26 _ _ _ _ _ _ ltac:(lia) D
  (RobFlags.bit_at _ _ H _ P) (PhysicalPc.get _ _ H _ _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B)),Y in E.
 exact E.
Qed.
End PipelineFillLine.
