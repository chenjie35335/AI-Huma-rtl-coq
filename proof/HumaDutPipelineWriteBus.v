From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.
From Huma Require Import HumaDutExMulCapture.

Import ExMulCapture.
Module PipelineWriteBus.
Import ArbBus.
Definition wires:=
 Cat (Cat (Wire 1 (direct (L 193222 120 152) 1)) (Wire 1 (direct (L 193216 120 148) 1)))
 (Cat (Wire 1 (direct (L 193209 120 144) 1)) (Wire 1 (direct (L 193203 120 140) 1))).
Definition bus:=L 193982 122 916.
Definition spare:=L 193986 122 917.
Definition zeros:=L 193985 0 476.
Definition mask e:=VExprBinOp VBinBAnd (expr wires) e.
Lemma layout : valid wires /\ drives bus 4 (mask (RV.lit 4 15)) /\
 drives spare 4 (mask (op zeros)) /\ drives zeros 4 (VExprUniOp VUniNeg (RV.resize 4 (RV.lit 4 15))).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma exact4 d st:observed d st ->
 word st (id bus)=val st wires /\ word st (id spare)=0.
Proof.
 intro H. destruct layout as (V&B&S&Z).
 destruct (evaluate _ _ _ H V) as [M E]. change (0<=val st wires<16) in M.
 change (ev d st (expr wires)=value 4 (val st wires)) in E.
 assert (F:ev d st (op zeros)=value 4 0).
 { apply (compute _ _ H _ _ _ _ _ _ Z). reflexivity. }
 split.
 - apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ B)).
   apply (compute _ _ H _ _ _ _ _ _ B). unfold mask,ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in E. rewrite E. generalize (val st wires) M. intros x.
   assert (T:0<=x<16 -> x=0 \/ x=1 \/ x=2 \/ x=3 \/ x=4 \/ x=5 \/ x=6 \/ x=7 \/ x=8 \/ x=9 \/ x=10 \/ x=11 \/ x=12 \/ x=13 \/ x=14 \/ x=15) by lia.
   intro A. specialize (T A). repeat destruct T as [->|T];try reflexivity. rewrite T;reflexivity.
 - apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ S)).
   apply (compute _ _ H _ _ _ _ _ _ S). unfold mask,ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in E,F. rewrite E,F. generalize (val st wires) M. intros x.
   assert (T:0<=x<16 -> x=0 \/ x=1 \/ x=2 \/ x=3 \/ x=4 \/ x=5 \/ x=6 \/ x=7 \/ x=8 \/ x=9 \/ x=10 \/ x=11 \/ x=12 \/ x=13 \/ x=14 \/ x=15) by lia.
   intro A. specialize (T A). repeat destruct T as [->|T];try reflexivity. rewrite T;reflexivity.
Qed.
End PipelineWriteBus.
