From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Local Open Scope Z_scope.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotFields.
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutStqDataReg.
From Huma Require Import HumaDutNpcDeepLdIqTagBits HumaDutStqFastTypeQBClear HumaDutPrfEdge HumaDutBus HumaDutExMulCapture HumaDutReadZero HumaDutCapture.
Module PipelineWakeCsrMask.
Import ArbBus CsrNormalSlotMux CsrNormalSlotFields StqWrite.
Lemma sampled st ex h :
 PrfEdge.timing st ex -> load st=true -> 0<=h<32 ->
 Z.testbit (word ex 236675) h=Z.testbit (incoming st 38 32) h && negb (StqFastTypeQBClear.cleared st h).
Proof.
 intros (d & a & H & _ & R & J & U) A B.
 assert (T:Capture.ff 32 (ExMulCapture.direct (ReadZero.L 236675 849 703) 32)
   (ReadZero.t (ReadZero.L 329598 744 740) 257 26)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ J U _ _ _ T) as K.
 change (word ex 236675=cut (word st 329598) 26 32) in K.
 rewrite K,(shifted _ _ H R).
 change (Z.testbit (cut (parts (cut (word st 52781) 58 199)
    (parts (word st 52782) (cut (word st 52781) 0 26) 32 26) 199 58) 26 32) h=Z.testbit (incoming st 38 32) h && negb (StqFastTypeQBClear.cleared st h)).
 rewrite !cut_split by lia. rewrite (proj2 (Z.ltb_lt 26 58) ltac:(lia)),Z.ltb_irrefl. replace (26-26) with 0 by lia.
 rewrite (cut_zero (word st 52782) 32) by lia.
 rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get d _ H 52782 32 743 660 ltac:(vm_compute;auto)))).
 pose proof (NpcDeepLdIqTagBits.masked _ _ H (Bus.Tap 52781 257 (Some 26) 651 526) (ReadZero.L 52782 743 660) h
    ltac:(vm_compute;repeat split;auto;discriminate) ltac:(vm_compute;reflexivity) B) as Q.
 change (Z.testbit (word st 52782) h=Z.testbit (cut (word st 52781) 26 32) h && negb (StqFastTypeQBClear.cleared st h)) in Q.
 rewrite Q,(chosen _ _ H). unfold packet. rewrite A.
 assert (X:cut (val st fresh) 26 32=incoming st 38 32).
 { cbv [fresh val width pin sub]. repeat (rewrite cut_split by lia;match goal with |-context[?i <? ?j] => let b:=eval vm_compute in (i<?j) in change (i<?j) with b; cbn beta iota end).
   change (cut (cut (word st 16304) 38 82) 0 32=incoming st 38 32). apply StqDataReg.nested;lia. }
 now rewrite X.
Qed.
End PipelineWakeCsrMask.
