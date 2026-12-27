From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutExMulCapture.
From Huma Require Import HumaDutPipelineWriteL3 HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqLsuValid
 HumaDutNpcDeepLdEligible.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module PipelineWriteRows.
Import ArbBus NpcDeepLdIqLsuValid.
Definition rows (rs:bool):=if rs then [L 129666 567 965;
 L 130088 567 964;
 L 130497 567 963;
 L 130912 567 962;
 L 131319 567 961;
 L 131703 567 960;
 L 132136 567 959;
 L 132526 567 958;
 L 132889 567 957;
 L 133284 567 956;
 L 133674 567 954;
 L 134093 567 953;
 L 134530 567 952;
 L 134940 567 951;
 L 135335 567 950;
 L 135732 567 949;
 L 136127 567 948;
 L 136529 567 947;
 L 136965 567 946;
 L 137393 567 945;
 L 137787 567 943;
 L 138174 567 942;
 L 138574 567 941;
 L 138963 567 940;
 L 139400 567 939;
 L 139834 567 938;
 L 140238 567 937;
 L 140619 567 936;
 L 141018 567 935;
 L 141403 567 934;
 L 141842 567 932;
 L 142278 567 931;
 L 142675 567 930;
 L 143060 567 929;
 L 143460 567 928;
 L 143843 567 927;
 L 144276 567 926;
 L 144713 567 925;
 L 145117 567 924;
 L 145505 567 923;
 L 145902 567 921;
 L 146288 567 920;
 L 146712 567 919;
 L 147148 567 915;
 L 147555 567 914;
 L 147948 567 913;
 L 148348 567 912;
 L 148739 567 911;
 L 149147 567 910;
 L 149584 567 909;
 L 150007 567 907;
 L 150399 567 906;
 L 150791 567 905;
 L 151189 567 904;
 L 151583 567 903;
 L 152018 567 966;
 L 152455 567 955;
 L 152855 567 944;
 L 153250 567 933;
 L 153645 567 922;
 L 154049 567 908;
 L 154452 567 916;
 L 154861 567 918;
 L 155275 567 917]
 else [L 129660 122 64;
 L 130082 122 65;
 L 130492 122 66;
 L 130907 122 67;
 L 131312 122 68;
 L 131697 122 69;
 L 132131 122 70;
 L 132521 122 71;
 L 132883 122 72;
 L 133279 122 73;
 L 133669 122 74;
 L 134087 122 75;
 L 134523 122 76;
 L 134935 122 77;
 L 135330 122 78;
 L 135726 122 79;
 L 136122 122 80;
 L 136523 122 81;
 L 136959 122 82;
 L 137388 122 83;
 L 137782 122 84;
 L 138168 122 85;
 L 138569 122 86;
 L 138958 122 87;
 L 139394 122 88;
 L 139828 122 89;
 L 140233 122 90;
 L 140613 122 91;
 L 141012 122 92;
 L 141398 122 93;
 L 141836 122 94;
 L 142272 122 95;
 L 142669 122 96;
 L 143055 122 97;
 L 143454 122 98;
 L 143838 122 99;
 L 144271 122 100;
 L 144707 122 101;
 L 145112 122 102;
 L 145500 122 103;
 L 145896 122 104;
 L 146283 122 105;
 L 146706 122 106;
 L 147143 122 107;
 L 147550 122 108;
 L 147943 122 109;
 L 148343 122 110;
 L 148734 122 111;
 L 149141 122 112;
 L 149578 122 113;
 L 150002 122 114;
 L 150394 122 115;
 L 150785 122 116;
 L 151184 122 117;
 L 151577 122 118;
 L 152012 122 119;
 L 152450 122 120;
 L 152850 122 121;
 L 153244 122 122;
 L 153639 122 123;
 L 154043 122 124;
 L 154446 122 125;
 L 154855 122 126;
 L 155269 122 127].
Definition row rs q:=nth (Z.to_nat q) (rows rs) (L 0 0 0).
Definition bank rs q:=id (row rs q).
Fixpoint pack (bits:list link) (n:nat) :=
 match n with
 | O=>Wire 1 (NpcDeepLdEligible.whole (hd (L 0 0 0) bits))
 | S m=>Cat (pack (skipn (2^m) bits) m) (pack bits m)
 end.
Definition wires rs:=pack (rows rs) 6.
Definition route (rs:bool) i:=if rs then PipelineWriteL3.e (PipelineWriteL3.path i) else grant (line i).
Definition addr (rs:bool) i:=if rs then t (snd (PipelineWriteIndex.route i)) 32 0
 else ExMulCapture.direct (snd (fst (PipelineWriteIndex.route i))) 6.
Definition gate rs i:=VExprBinOp VBinShr (expr (wires rs))
 (VExprBinOp VBinMul (tap_expr 6 (addr rs i)) (RV.num 1)).
Lemma check rs i:(14<=i<18)%nat ->
 proper 6 (addr rs i) /\ drives (route rs i) 1 (gate rs i).
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]],rs;vm_compute;repeat constructor;discriminate.
Qed.
Local Definition rowmask := Eval vm_compute in map (fun n=>existsb (Nat.eqb n) [122;567]%nat) (seq 0 568).
Lemma valid rs : ArbBus.valid (wires rs) /\ width (wires rs)=64.
Proof. split;[apply (NpcBankCheck.bus_ok rowmask)|];destruct rs;vm_compute;reflexivity. Qed.
Lemma fields rs : forallb (fun n=>NpcDeepLdEligible.fieldb (wires rs) (Z.of_nat n) (row rs (Z.of_nat n))) (seq 0 64)=true.
Proof. destruct rs;vm_compute;reflexivity. Qed.
End PipelineWriteRows.
