From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutCsrWrite HumaDutCsrIrq.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import CsrWrite.

Local Open Scope Z_scope.

From Huma Require Import HumaDutPc.

Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrNormalIssue.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrNormalSlotFields HumaDutPrfBank HumaDutPrfPort.
Import CsrNormalSlotFields Bus.
Local Open Scope Z_scope.
Module CsrPathPrf.
Definition tag st := incoming st 151 7.
Definition skip st := (incoming st 125 1 =? 0) || (tag st =? 0).
Definition bypass st := flag st 45086.
Definition source st :=
 if skip st then 0 else if bypass st then word st 45087 else PrfBank.read st (tag st).
Definition tag_pin o w := tap_expr w (Tap 16304 165 (Some o) 395 28).
Definition idx := VExprUniOp VUniNeg (RV.resize 8 (join 8 7 (RV.lit 1 0) (tag_pin 151 7))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Lemma slice o w : 0<=o -> 0<w -> o+w<=165 ->
 good d st w (tag_pin o w) (incoming st o w).
Proof.
 intros I W B. exact (good_tap _ _ H w (Tap 16304 165 (Some o) 395 28) W
   ltac:(split;[vm_compute;auto|cbn [offset size];lia])).
Qed.
Lemma index :
 rd d st 44688=value 8 (255-tag st) /\ PhysicalGuard.read d st 45082 (tag st=?0).
Proof.
 pose proof (slice 151 7 ltac:(lia) ltac:(lia) ltac:(lia)) as [A R].
 change (0<=tag st<128) in A. change (ev d st (tag_pin 151 7)=value 7 (tag st)) in R.
 split.
 - apply (compute _ _ H 44688 8 402 262 idx _ ltac:(vm_compute;reflexivity)).
   unfold idx,ev,join,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite R.
   assert (K:tag st=Z.of_nat (Z.to_nat (tag st))) by lia.
   assert (N:(Z.to_nat (tag st)<128)%nat) by lia.
   rewrite K. remember (Z.to_nat (tag st)) as i. do 128 (destruct i;[reflexivity|]). lia.
 - apply (compute _ _ H 45082 1 402 306 (VExprUniOp VUniNot (tag_pin 151 7)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite R.
   assert (K:tag st=Z.of_nat (Z.to_nat (tag st))) by lia.
   assert (N:(Z.to_nat (tag st)<128)%nat) by lia.
   rewrite K. remember (Z.to_nat (tag st)) as i. do 128 (destruct i;[reflexivity|]). lia.
Qed.
Lemma blank : PhysicalGuard.read d st 45083 (skip st).
Proof.
 apply (CsrIrq.lor d st H 45083 405 72 45081 45082 _ _ ltac:(vm_compute;reflexivity));[|exact (proj2 index)].
 apply (compute _ _ H 45081 1 402 305 (VExprUniOp VUniNot (tag_pin 125 1)) _ ltac:(vm_compute;reflexivity)).
 destruct (slice 125 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [A R].
 unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite R.
 assert (incoming st 125 1=0 \/ incoming st 125 1=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma bank : good d st 32 (node 44692) (PrfBank.read st (tag st)).
Proof.
 assert (A:0<=tag st<128) by exact (proj1 (slice 151 7 ltac:(lia) ltac:(lia) ltac:(lia))).
 destruct (PrfPort.controls d st 44688 _ A (proj1 index)) as [Q [G L]].
 pose proof (compute _ _ H 44689 1 405 27 (PrfPort.legal_index 44688) _ ltac:(vm_compute;reflexivity) L) as K.
 destruct (PrfBank.access _ _ H _ _ A Q) as [V S].
 pose proof (compute _ _ H 44690 32 405 28 (PrfBank.shift 44688) _ ltac:(vm_compute;reflexivity) S) as Raw.
 pose proof (mux_value _ _ H 44691 32 407 365 (node 44689) 44690 362184 _ ltac:(vm_compute;reflexivity) ltac:(lia) V K Raw (U _ 0%nat 22%nat ltac:(vm_compute;reflexivity))) as Mid.
 split;[exact V|]. exact (mux_value _ _ H 44692 32 415 20 (PrfPort.high 44688) 44691 362185 _
   ltac:(vm_compute;reflexivity) ltac:(lia) V G Mid (U _ 0%nat 23%nat ltac:(vm_compute;reflexivity))).
Qed.
Lemma operand : CsrNormalIssue.operand st=source st.
Proof.
 pose proof (tap_bit d st H 45086 508 487 ltac:(vm_compute;auto)) as F.
 pose proof (mux _ _ H 333942 648 477 32 45086 (node 45087) (node 44692) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) F (PhysicalPc.get _ _ H 45087 32 644 152 ltac:(vm_compute;auto)) bank) as [B P].
 pose proof blank as Z0.
 destruct (U 383066 9%nat 202%nat ltac:(vm_compute;reflexivity)) as [u Q].
 apply (CsrWrite.same d st 333944). unfold source,bypass.
 split;[destruct (skip st);[lia|exact B]|].
 apply (compute _ _ H 333944 32 650 789 (VExprCond (node 45083) (RV.lit 32 0) (node 333943)) _
   ltac:(vm_compute;reflexivity)).
 apply resize_same;[lia|destruct (skip st);[lia|exact B]|].
 destruct (typed _ _ H 649 554 333943 32 ltac:(vm_compute;auto)) as [L [v [_ R]]].
 assert (J:rd d st 333943=value 32 (if flag st 45086 then word st 45087 else PrfBank.read st (tag st)) \/ skip st=true).
 { destruct (skip st);[auto|]. left.
   apply (compute _ _ H 333943 32 649 554 (VExprCond (node 45083) (node 383066) (node 333942)) _ ltac:(vm_compute;reflexivity)).
   apply resize_same;[lia|exact B|]. unfold ev,node. cbn [evalExpr].
   unfold PhysicalGuard.read,rd in Z0. unfold rd in Q. unfold ev,node in P. cbn [evalExpr] in P. now rewrite Z0,Q,P. }
 unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read,rd in Z0. rewrite Z0.
 destruct (skip st);[unfold rd in L;rewrite L,R;reflexivity|].
 destruct J as [D|D];[unfold rd in D;rewrite D;reflexivity|discriminate].
Qed.
End Circuit.
End CsrPathPrf.
