From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextMap.
From Huma Require Import HumaDutResultCheck HumaDutResult HumaDutMoveTree HumaDutStqFastTypeQBDMux.
Module StqFastTypeQBDRat.
Import StateNextMuxTree StateNextMap MoveTree.
Definition addr i:=L (256324+29*Z.of_nat i) 863 (242+29*i).
Definition sel i k:=match k with O=>not5 (op (addr i)) | S _=>
 VExprBinOp VBinEq (op (addr i)) (RV.lit 6 (Z.of_nat k)) end.
Fixpoint wired f i tr:=match tr with
| Leaf o s k => (k<33)%nat /\ WbRobMask.shape f (slot k) 7 /\
 WbRobMask.eqn_at f s 1 (sel i k) /\
 WbRobMask.eqn_at f o 7 (land (op (slot k)) (spread (op s)))
| Join o x y=>WbRobMask.eqn_at f o 7 (VExprBinOp VBinBOr (op (root x)) (op (root y))) /\
 wired f i x /\ wired f i y end.
Local Definition pin_at (k p i:Z) := ReadZero.L k (Z.to_nat p) (Z.to_nat i).
Definition trees:=[
(Join (pin_at 204901 269 23) (Join (pin_at 204899 268 223) (Join (pin_at 204897 267 801) (Join (pin_at 204895 266 486) (Join (pin_at 204893 253 22) (Join (pin_at 204891 250 556) (Join (pin_at 204889 249 22) (Join (pin_at 204887 246 251) (Join (pin_at 204885 221 822) (Join (pin_at 204883 217 291) (Join (pin_at 204881 198 254) (Join (pin_at 204879 197 148) (Join (pin_at 204877 196 131) (Join (pin_at 204875 193 476) (Join (pin_at 204873 191 185) (Join (pin_at 204871 190 203) (Join (pin_at 204869 168 65) (Join (pin_at 204867 162 459) (Join (pin_at 204865 161 582) (Join (pin_at 204863 160 541) (Join (pin_at 204861 158 152) (Join (pin_at 204859 156 440) (Join (pin_at 204857 133 724) (Join (pin_at 204855 132 101) (Join (pin_at 204853 130 12) (Join (pin_at 204851 125 182) (Join (pin_at 204849 122 634) (Join (pin_at 204847 120 69) (Join (pin_at 204845 116 344) (Join (pin_at 204843 110 440) (Join (pin_at 204841 106 134) (Join (pin_at 204839 102 8) (Leaf (pin_at 204837 63 70) (pin_at 204800 14 880) 0)
    (Leaf (pin_at 204838 63 71) (pin_at 204801 14 881) 1))
    (Leaf (pin_at 204840 63 72) (pin_at 204802 14 882) 2))
    (Leaf (pin_at 204842 63 73) (pin_at 204803 14 883) 3))
    (Leaf (pin_at 204844 63 74) (pin_at 204805 14 884) 4))
    (Leaf (pin_at 204846 63 75) (pin_at 204806 14 885) 5))
    (Leaf (pin_at 204848 63 76) (pin_at 204807 14 886) 6))
    (Leaf (pin_at 204850 63 77) (pin_at 204808 14 887) 7))
    (Leaf (pin_at 204852 63 78) (pin_at 204809 14 888) 8))
    (Leaf (pin_at 204854 63 79) (pin_at 204811 14 889) 9))
    (Leaf (pin_at 204856 63 80) (pin_at 204812 14 890) 10))
    (Leaf (pin_at 204858 63 81) (pin_at 204813 14 891) 11))
    (Leaf (pin_at 204860 63 82) (pin_at 204814 14 892) 12))
    (Leaf (pin_at 204862 63 83) (pin_at 204815 14 893) 13))
    (Leaf (pin_at 204864 63 84) (pin_at 204817 14 894) 14))
    (Leaf (pin_at 204866 63 85) (pin_at 204818 14 895) 15))
    (Leaf (pin_at 204868 63 86) (pin_at 204819 14 896) 16))
    (Leaf (pin_at 204870 63 87) (pin_at 204820 14 897) 17))
    (Leaf (pin_at 204872 63 88) (pin_at 204821 14 898) 18))
    (Leaf (pin_at 204874 63 89) (pin_at 204822 14 899) 19))
    (Leaf (pin_at 204876 63 90) (pin_at 204823 14 900) 20))
    (Leaf (pin_at 204878 63 91) (pin_at 204824 14 901) 21))
    (Leaf (pin_at 204880 63 92) (pin_at 204825 14 902) 22))
    (Leaf (pin_at 204882 63 93) (pin_at 204826 14 903) 23))
    (Leaf (pin_at 204884 63 94) (pin_at 204828 14 904) 24))
    (Leaf (pin_at 204886 63 95) (pin_at 204829 14 905) 25))
    (Leaf (pin_at 204888 63 96) (pin_at 204830 14 906) 26))
    (Leaf (pin_at 204890 63 97) (pin_at 204831 14 907) 27))
    (Leaf (pin_at 204892 63 98) (pin_at 204832 14 908) 28))
    (Leaf (pin_at 204894 63 99) (pin_at 204833 14 909) 29))
    (Leaf (pin_at 204896 63 100) (pin_at 204834 14 910) 30))
    (Leaf (pin_at 204898 63 101) (pin_at 204835 14 911) 31))
    (Leaf (pin_at 204900 63 102) (pin_at 204836 14 912) 32));
(Join (pin_at 204999 269 24) (Join (pin_at 204997 268 224) (Join (pin_at 204995 267 802) (Join (pin_at 204993 266 487) (Join (pin_at 204991 253 23) (Join (pin_at 204989 250 557) (Join (pin_at 204987 249 23) (Join (pin_at 204985 246 252) (Join (pin_at 204983 221 823) (Join (pin_at 204981 217 292) (Join (pin_at 204979 198 255) (Join (pin_at 204977 197 149) (Join (pin_at 204975 196 132) (Join (pin_at 204973 193 477) (Join (pin_at 204971 191 186) (Join (pin_at 204969 190 204) (Join (pin_at 204967 168 66) (Join (pin_at 204965 162 460) (Join (pin_at 204963 161 583) (Join (pin_at 204961 160 542) (Join (pin_at 204959 158 153) (Join (pin_at 204957 156 441) (Join (pin_at 204955 133 725) (Join (pin_at 204953 132 102) (Join (pin_at 204951 130 13) (Join (pin_at 204949 125 183) (Join (pin_at 204947 122 635) (Join (pin_at 204945 120 70) (Join (pin_at 204943 116 345) (Join (pin_at 204941 110 441) (Join (pin_at 204939 106 135) (Join (pin_at 204937 102 9) (Leaf (pin_at 204935 63 103) (pin_at 204902 14 914) 0)
    (Leaf (pin_at 204936 63 104) (pin_at 204903 14 915) 1))
    (Leaf (pin_at 204938 63 105) (pin_at 204904 14 916) 2))
    (Leaf (pin_at 204940 63 106) (pin_at 204905 14 917) 3))
    (Leaf (pin_at 204942 63 107) (pin_at 204906 14 918) 4))
    (Leaf (pin_at 204944 63 108) (pin_at 204907 14 919) 5))
    (Leaf (pin_at 204946 63 109) (pin_at 204908 14 920) 6))
    (Leaf (pin_at 204948 63 110) (pin_at 204909 14 921) 7))
    (Leaf (pin_at 204950 63 111) (pin_at 204910 14 922) 8))
    (Leaf (pin_at 204952 63 112) (pin_at 204911 14 923) 9))
    (Leaf (pin_at 204954 63 113) (pin_at 204912 14 924) 10))
    (Leaf (pin_at 204956 63 114) (pin_at 204913 14 925) 11))
    (Leaf (pin_at 204958 63 115) (pin_at 204914 14 926) 12))
    (Leaf (pin_at 204960 63 116) (pin_at 204915 14 927) 13))
    (Leaf (pin_at 204962 63 117) (pin_at 204916 14 928) 14))
    (Leaf (pin_at 204964 63 118) (pin_at 204917 14 929) 15))
    (Leaf (pin_at 204966 63 119) (pin_at 204918 14 930) 16))
    (Leaf (pin_at 204968 63 120) (pin_at 204919 14 931) 17))
    (Leaf (pin_at 204970 63 121) (pin_at 204920 14 932) 18))
    (Leaf (pin_at 204972 63 122) (pin_at 204921 14 933) 19))
    (Leaf (pin_at 204974 63 123) (pin_at 204922 14 934) 20))
    (Leaf (pin_at 204976 63 124) (pin_at 204923 14 935) 21))
    (Leaf (pin_at 204978 63 125) (pin_at 204924 14 936) 22))
    (Leaf (pin_at 204980 63 126) (pin_at 204925 14 937) 23))
    (Leaf (pin_at 204982 63 127) (pin_at 204926 14 938) 24))
    (Leaf (pin_at 204984 63 128) (pin_at 204927 14 939) 25))
    (Leaf (pin_at 204986 63 129) (pin_at 204928 14 940) 26))
    (Leaf (pin_at 204988 63 130) (pin_at 204929 14 941) 27))
    (Leaf (pin_at 204990 63 131) (pin_at 204930 14 942) 28))
    (Leaf (pin_at 204992 63 132) (pin_at 204931 14 943) 29))
    (Leaf (pin_at 204994 63 133) (pin_at 204932 14 944) 30))
    (Leaf (pin_at 204996 63 134) (pin_at 204933 14 945) 31))
    (Leaf (pin_at 204998 63 135) (pin_at 204934 14 946) 32));
(Join (pin_at 205097 269 25) (Join (pin_at 205095 268 225) (Join (pin_at 205093 267 803) (Join (pin_at 205091 266 488) (Join (pin_at 205089 253 24) (Join (pin_at 205087 250 558) (Join (pin_at 205085 249 24) (Join (pin_at 205083 246 253) (Join (pin_at 205081 221 824) (Join (pin_at 205079 217 293) (Join (pin_at 205077 198 256) (Join (pin_at 205075 197 150) (Join (pin_at 205073 196 133) (Join (pin_at 205071 193 478) (Join (pin_at 205069 191 187) (Join (pin_at 205067 190 205) (Join (pin_at 205065 168 67) (Join (pin_at 205063 162 461) (Join (pin_at 205061 161 584) (Join (pin_at 205059 160 543) (Join (pin_at 205057 158 154) (Join (pin_at 205055 156 442) (Join (pin_at 205053 133 726) (Join (pin_at 205051 132 103) (Join (pin_at 205049 130 14) (Join (pin_at 205047 125 184) (Join (pin_at 205045 122 636) (Join (pin_at 205043 120 71) (Join (pin_at 205041 116 346) (Join (pin_at 205039 110 442) (Join (pin_at 205037 106 136) (Join (pin_at 205035 102 10) (Leaf (pin_at 205033 63 136) (pin_at 205000 14 949) 0)
    (Leaf (pin_at 205034 63 137) (pin_at 205001 14 950) 1))
    (Leaf (pin_at 205036 63 138) (pin_at 205002 14 951) 2))
    (Leaf (pin_at 205038 63 139) (pin_at 205003 14 952) 3))
    (Leaf (pin_at 205040 63 140) (pin_at 205004 14 953) 4))
    (Leaf (pin_at 205042 63 141) (pin_at 205005 14 954) 5))
    (Leaf (pin_at 205044 63 142) (pin_at 205006 14 955) 6))
    (Leaf (pin_at 205046 63 143) (pin_at 205007 14 956) 7))
    (Leaf (pin_at 205048 63 144) (pin_at 205008 14 957) 8))
    (Leaf (pin_at 205050 63 145) (pin_at 205009 14 958) 9))
    (Leaf (pin_at 205052 63 146) (pin_at 205010 14 959) 10))
    (Leaf (pin_at 205054 63 147) (pin_at 205011 14 960) 11))
    (Leaf (pin_at 205056 63 148) (pin_at 205012 14 961) 12))
    (Leaf (pin_at 205058 63 149) (pin_at 205013 14 962) 13))
    (Leaf (pin_at 205060 63 150) (pin_at 205014 14 963) 14))
    (Leaf (pin_at 205062 63 151) (pin_at 205015 14 964) 15))
    (Leaf (pin_at 205064 63 152) (pin_at 205016 14 965) 16))
    (Leaf (pin_at 205066 63 153) (pin_at 205017 14 966) 17))
    (Leaf (pin_at 205068 63 154) (pin_at 205018 14 967) 18))
    (Leaf (pin_at 205070 63 155) (pin_at 205019 14 968) 19))
    (Leaf (pin_at 205072 63 156) (pin_at 205020 14 969) 20))
    (Leaf (pin_at 205074 63 157) (pin_at 205021 14 970) 21))
    (Leaf (pin_at 205076 63 158) (pin_at 205022 14 971) 22))
    (Leaf (pin_at 205078 63 159) (pin_at 205023 14 972) 23))
    (Leaf (pin_at 205080 63 160) (pin_at 205024 14 973) 24))
    (Leaf (pin_at 205082 63 161) (pin_at 205025 14 974) 25))
    (Leaf (pin_at 205084 63 162) (pin_at 205026 14 975) 26))
    (Leaf (pin_at 205086 63 163) (pin_at 205027 14 976) 27))
    (Leaf (pin_at 205088 63 164) (pin_at 205028 14 977) 28))
    (Leaf (pin_at 205090 63 165) (pin_at 205029 14 978) 29))
    (Leaf (pin_at 205092 63 166) (pin_at 205030 14 979) 30))
    (Leaf (pin_at 205094 63 167) (pin_at 205031 14 980) 31))
    (Leaf (pin_at 205096 63 168) (pin_at 205032 14 981) 32));
(Join (pin_at 205197 269 26) (Join (pin_at 205195 268 226) (Join (pin_at 205193 267 804) (Join (pin_at 205191 266 489) (Join (pin_at 205189 253 25) (Join (pin_at 205187 250 559) (Join (pin_at 205185 249 25) (Join (pin_at 205183 246 254) (Join (pin_at 205181 221 825) (Join (pin_at 205178 217 294) (Join (pin_at 205176 198 257) (Join (pin_at 205174 197 151) (Join (pin_at 205172 196 134) (Join (pin_at 205170 193 479) (Join (pin_at 205168 191 188) (Join (pin_at 205166 190 206) (Join (pin_at 205164 168 68) (Join (pin_at 205162 162 462) (Join (pin_at 205160 161 585) (Join (pin_at 205157 160 544) (Join (pin_at 205155 158 155) (Join (pin_at 205153 156 443) (Join (pin_at 205151 133 727) (Join (pin_at 205149 132 104) (Join (pin_at 205147 130 15) (Join (pin_at 205145 125 185) (Join (pin_at 205143 122 637) (Join (pin_at 205141 120 72) (Join (pin_at 205139 116 347) (Join (pin_at 205137 110 443) (Join (pin_at 205135 106 137) (Join (pin_at 205133 102 11) (Leaf (pin_at 205131 63 169) (pin_at 205098 14 985) 0)
    (Leaf (pin_at 205132 63 170) (pin_at 205099 14 986) 1))
    (Leaf (pin_at 205134 63 171) (pin_at 205100 14 987) 2))
    (Leaf (pin_at 205136 63 172) (pin_at 205101 14 988) 3))
    (Leaf (pin_at 205138 63 173) (pin_at 205102 14 989) 4))
    (Leaf (pin_at 205140 63 174) (pin_at 205103 14 990) 5))
    (Leaf (pin_at 205142 63 175) (pin_at 205104 14 991) 6))
    (Leaf (pin_at 205144 63 176) (pin_at 205105 14 992) 7))
    (Leaf (pin_at 205146 63 177) (pin_at 205106 14 993) 8))
    (Leaf (pin_at 205148 63 178) (pin_at 205107 14 994) 9))
    (Leaf (pin_at 205150 63 179) (pin_at 205108 14 995) 10))
    (Leaf (pin_at 205152 63 180) (pin_at 205109 14 996) 11))
    (Leaf (pin_at 205154 63 181) (pin_at 205110 14 997) 12))
    (Leaf (pin_at 205156 63 182) (pin_at 205111 14 998) 13))
    (Leaf (pin_at 205158 63 183) (pin_at 205112 14 999) 14))
    (Leaf (pin_at 205161 63 184) (pin_at 205113 14 1000) 15))
    (Leaf (pin_at 205163 63 185) (pin_at 205114 14 1001) 16))
    (Leaf (pin_at 205165 63 186) (pin_at 205115 14 1002) 17))
    (Leaf (pin_at 205167 63 187) (pin_at 205116 14 1003) 18))
    (Leaf (pin_at 205169 63 188) (pin_at 205117 14 1004) 19))
    (Leaf (pin_at 205171 63 189) (pin_at 205118 14 1005) 20))
    (Leaf (pin_at 205173 63 190) (pin_at 205119 14 1006) 21))
    (Leaf (pin_at 205175 63 191) (pin_at 205120 14 1007) 22))
    (Leaf (pin_at 205177 63 192) (pin_at 205121 14 1008) 23))
    (Leaf (pin_at 205179 63 193) (pin_at 205122 14 1009) 24))
    (Leaf (pin_at 205182 63 194) (pin_at 205123 14 1010) 25))
    (Leaf (pin_at 205184 63 195) (pin_at 205124 14 1011) 26))
    (Leaf (pin_at 205186 63 196) (pin_at 205125 14 1012) 27))
    (Leaf (pin_at 205188 63 197) (pin_at 205126 14 1013) 28))
    (Leaf (pin_at 205190 63 198) (pin_at 205127 14 1014) 29))
    (Leaf (pin_at 205192 63 199) (pin_at 205128 14 1015) 30))
    (Leaf (pin_at 205194 63 200) (pin_at 205129 14 1016) 31))
    (Leaf (pin_at 205196 63 201) (pin_at 205130 14 1017) 32));
(Join (pin_at 205302 269 27) (Join (pin_at 205300 268 227) (Join (pin_at 205298 267 805) (Join (pin_at 205296 266 490) (Join (pin_at 205294 253 26) (Join (pin_at 205292 250 560) (Join (pin_at 205290 249 26) (Join (pin_at 205287 246 255) (Join (pin_at 205285 221 826) (Join (pin_at 205283 217 295) (Join (pin_at 205281 198 258) (Join (pin_at 205279 197 152) (Join (pin_at 205277 196 135) (Join (pin_at 205275 193 480) (Join (pin_at 205273 191 189) (Join (pin_at 205271 190 207) (Join (pin_at 205269 168 69) (Join (pin_at 205266 162 463) (Join (pin_at 205264 161 586) (Join (pin_at 205262 160 545) (Join (pin_at 205260 158 156) (Join (pin_at 205258 156 444) (Join (pin_at 205256 133 728) (Join (pin_at 205254 132 105) (Join (pin_at 205252 130 16) (Join (pin_at 205250 125 186) (Join (pin_at 205248 122 638) (Join (pin_at 205245 120 73) (Join (pin_at 205243 116 348) (Join (pin_at 205241 110 444) (Join (pin_at 205239 106 138) (Join (pin_at 205237 102 12) (Leaf (pin_at 205235 63 202) (pin_at 205199 14 1022) 0)
    (Leaf (pin_at 205236 63 203) (pin_at 205200 14 1023) 1))
    (Leaf (pin_at 205238 63 204) (pin_at 205201 14 1024) 2))
    (Leaf (pin_at 205240 63 205) (pin_at 205202 14 1025) 3))
    (Leaf (pin_at 205242 63 206) (pin_at 205203 14 1026) 4))
    (Leaf (pin_at 205244 63 207) (pin_at 205204 14 1027) 5))
    (Leaf (pin_at 205247 63 208) (pin_at 205205 14 1028) 6))
    (Leaf (pin_at 205249 63 209) (pin_at 205206 14 1029) 7))
    (Leaf (pin_at 205251 63 210) (pin_at 205207 14 1030) 8))
    (Leaf (pin_at 205253 63 211) (pin_at 205208 14 1031) 9))
    (Leaf (pin_at 205255 63 212) (pin_at 205210 14 1032) 10))
    (Leaf (pin_at 205257 63 213) (pin_at 205211 14 1033) 11))
    (Leaf (pin_at 205259 63 214) (pin_at 205212 14 1034) 12))
    (Leaf (pin_at 205261 63 215) (pin_at 205213 14 1035) 13))
    (Leaf (pin_at 205263 63 216) (pin_at 205214 14 1036) 14))
    (Leaf (pin_at 205265 63 217) (pin_at 205215 14 1037) 15))
    (Leaf (pin_at 205268 63 218) (pin_at 205216 14 1038) 16))
    (Leaf (pin_at 205270 63 219) (pin_at 205217 14 1039) 17))
    (Leaf (pin_at 205272 63 220) (pin_at 205218 14 1040) 18))
    (Leaf (pin_at 205274 63 221) (pin_at 205219 14 1041) 19))
    (Leaf (pin_at 205276 63 222) (pin_at 205221 14 1042) 20))
    (Leaf (pin_at 205278 63 223) (pin_at 205222 14 1043) 21))
    (Leaf (pin_at 205280 63 224) (pin_at 205223 14 1044) 22))
    (Leaf (pin_at 205282 63 225) (pin_at 205224 14 1045) 23))
    (Leaf (pin_at 205284 63 226) (pin_at 205225 14 1046) 24))
    (Leaf (pin_at 205286 63 227) (pin_at 205226 14 1047) 25))
    (Leaf (pin_at 205289 63 228) (pin_at 205227 14 1048) 26))
    (Leaf (pin_at 205291 63 229) (pin_at 205228 14 1049) 27))
    (Leaf (pin_at 205293 63 230) (pin_at 205229 14 1050) 28))
    (Leaf (pin_at 205295 63 231) (pin_at 205230 14 1051) 29))
    (Leaf (pin_at 205297 63 232) (pin_at 205232 14 1052) 30))
    (Leaf (pin_at 205299 63 233) (pin_at 205233 14 1053) 31))
    (Leaf (pin_at 205301 63 234) (pin_at 205234 14 1054) 32));
(Join (pin_at 205407 269 28) (Join (pin_at 205405 268 228) (Join (pin_at 205403 267 806) (Join (pin_at 205401 266 491) (Join (pin_at 205399 253 27) (Join (pin_at 205397 250 561) (Join (pin_at 205394 249 27) (Join (pin_at 205392 246 256) (Join (pin_at 205390 221 827) (Join (pin_at 205388 217 296) (Join (pin_at 205386 198 259) (Join (pin_at 205384 197 153) (Join (pin_at 205382 196 136) (Join (pin_at 205380 193 481) (Join (pin_at 205378 191 190) (Join (pin_at 205376 190 208) (Join (pin_at 205373 168 70) (Join (pin_at 205371 162 464) (Join (pin_at 205369 161 587) (Join (pin_at 205367 160 546) (Join (pin_at 205365 158 157) (Join (pin_at 205363 156 445) (Join (pin_at 205361 133 729) (Join (pin_at 205359 132 106) (Join (pin_at 205357 130 17) (Join (pin_at 205355 125 187) (Join (pin_at 205352 122 639) (Join (pin_at 205350 120 74) (Join (pin_at 205348 116 349) (Join (pin_at 205346 110 445) (Join (pin_at 205344 106 139) (Join (pin_at 205342 102 13) (Leaf (pin_at 205340 63 235) (pin_at 205303 14 1060) 0)
    (Leaf (pin_at 205341 63 236) (pin_at 205305 14 1061) 1))
    (Leaf (pin_at 205343 63 237) (pin_at 205306 14 1062) 2))
    (Leaf (pin_at 205345 63 238) (pin_at 205307 14 1063) 3))
    (Leaf (pin_at 205347 63 239) (pin_at 205308 14 1064) 4))
    (Leaf (pin_at 205349 63 240) (pin_at 205309 14 1065) 5))
    (Leaf (pin_at 205351 63 241) (pin_at 205310 14 1066) 6))
    (Leaf (pin_at 205353 63 242) (pin_at 205311 14 1067) 7))
    (Leaf (pin_at 205356 63 243) (pin_at 205312 14 1068) 8))
    (Leaf (pin_at 205358 63 244) (pin_at 205313 14 1069) 9))
    (Leaf (pin_at 205360 63 245) (pin_at 205314 14 1070) 10))
    (Leaf (pin_at 205362 63 246) (pin_at 205316 14 1071) 11))
    (Leaf (pin_at 205364 63 247) (pin_at 205317 14 1072) 12))
    (Leaf (pin_at 205366 63 248) (pin_at 205318 14 1073) 13))
    (Leaf (pin_at 205368 63 249) (pin_at 205319 14 1074) 14))
    (Leaf (pin_at 205370 63 250) (pin_at 205320 14 1075) 15))
    (Leaf (pin_at 205372 63 251) (pin_at 205321 14 1076) 16))
    (Leaf (pin_at 205374 63 252) (pin_at 205322 14 1077) 17))
    (Leaf (pin_at 205377 63 253) (pin_at 205323 14 1078) 18))
    (Leaf (pin_at 205379 63 254) (pin_at 205324 14 1079) 19))
    (Leaf (pin_at 205381 63 255) (pin_at 205325 14 1080) 20))
    (Leaf (pin_at 205383 63 256) (pin_at 205327 14 1081) 21))
    (Leaf (pin_at 205385 63 257) (pin_at 205328 14 1082) 22))
    (Leaf (pin_at 205387 63 258) (pin_at 205329 14 1083) 23))
    (Leaf (pin_at 205389 63 259) (pin_at 205330 14 1084) 24))
    (Leaf (pin_at 205391 63 260) (pin_at 205331 14 1085) 25))
    (Leaf (pin_at 205393 63 261) (pin_at 205332 14 1086) 26))
    (Leaf (pin_at 205395 63 262) (pin_at 205333 14 1087) 27))
    (Leaf (pin_at 205398 63 263) (pin_at 205334 14 1088) 28))
    (Leaf (pin_at 205400 63 264) (pin_at 205335 14 1089) 29))
    (Leaf (pin_at 205402 63 265) (pin_at 205336 14 1090) 30))
    (Leaf (pin_at 205404 63 266) (pin_at 205338 14 1091) 31))
    (Leaf (pin_at 205406 63 267) (pin_at 205339 14 1092) 32));
(Join (pin_at 205510 269 29) (Join (pin_at 205508 268 229) (Join (pin_at 205506 267 807) (Join (pin_at 205504 266 492) (Join (pin_at 205502 253 28) (Join (pin_at 205500 250 562) (Join (pin_at 205498 249 28) (Join (pin_at 205496 246 257) (Join (pin_at 205494 221 828) (Join (pin_at 205491 217 297) (Join (pin_at 205489 198 260) (Join (pin_at 205487 197 154) (Join (pin_at 205485 196 137) (Join (pin_at 205483 193 482) (Join (pin_at 205481 191 191) (Join (pin_at 205479 190 209) (Join (pin_at 205477 168 71) (Join (pin_at 205475 162 465) (Join (pin_at 205473 161 588) (Join (pin_at 205470 160 547) (Join (pin_at 205468 158 158) (Join (pin_at 205466 156 446) (Join (pin_at 205464 133 730) (Join (pin_at 205462 132 107) (Join (pin_at 205460 130 18) (Join (pin_at 205458 125 188) (Join (pin_at 205456 122 640) (Join (pin_at 205454 120 75) (Join (pin_at 205452 116 350) (Join (pin_at 205450 110 446) (Join (pin_at 205448 106 140) (Join (pin_at 205446 102 14) (Leaf (pin_at 205444 63 268) (pin_at 205408 14 1099) 0)
    (Leaf (pin_at 205445 63 269) (pin_at 205409 15 0) 1))
    (Leaf (pin_at 205447 63 270) (pin_at 205410 15 1) 2))
    (Leaf (pin_at 205449 63 271) (pin_at 205412 15 2) 3))
    (Leaf (pin_at 205451 63 272) (pin_at 205413 15 3) 4))
    (Leaf (pin_at 205453 63 273) (pin_at 205414 15 4) 5))
    (Leaf (pin_at 205455 63 274) (pin_at 205415 15 5) 6))
    (Leaf (pin_at 205457 63 275) (pin_at 205416 15 6) 7))
    (Leaf (pin_at 205459 63 276) (pin_at 205417 15 7) 8))
    (Leaf (pin_at 205461 63 277) (pin_at 205418 15 8) 9))
    (Leaf (pin_at 205463 63 278) (pin_at 205419 15 9) 10))
    (Leaf (pin_at 205465 63 279) (pin_at 205420 15 10) 11))
    (Leaf (pin_at 205467 63 280) (pin_at 205421 15 11) 12))
    (Leaf (pin_at 205469 63 281) (pin_at 205423 15 12) 13))
    (Leaf (pin_at 205472 63 282) (pin_at 205424 15 13) 14))
    (Leaf (pin_at 205474 63 283) (pin_at 205425 15 14) 15))
    (Leaf (pin_at 205476 63 284) (pin_at 205426 15 15) 16))
    (Leaf (pin_at 205478 63 285) (pin_at 205427 15 16) 17))
    (Leaf (pin_at 205480 63 286) (pin_at 205428 15 17) 18))
    (Leaf (pin_at 205482 63 287) (pin_at 205429 15 18) 19))
    (Leaf (pin_at 205484 63 288) (pin_at 205430 15 19) 20))
    (Leaf (pin_at 205486 63 289) (pin_at 205431 15 20) 21))
    (Leaf (pin_at 205488 63 290) (pin_at 205432 15 21) 22))
    (Leaf (pin_at 205490 63 291) (pin_at 205434 15 22) 23))
    (Leaf (pin_at 205493 63 292) (pin_at 205435 15 23) 24))
    (Leaf (pin_at 205495 63 293) (pin_at 205436 15 24) 25))
    (Leaf (pin_at 205497 63 294) (pin_at 205437 15 25) 26))
    (Leaf (pin_at 205499 63 295) (pin_at 205438 15 26) 27))
    (Leaf (pin_at 205501 63 296) (pin_at 205439 15 27) 28))
    (Leaf (pin_at 205503 63 297) (pin_at 205440 15 28) 29))
    (Leaf (pin_at 205505 63 298) (pin_at 205441 15 29) 30))
    (Leaf (pin_at 205507 63 299) (pin_at 205442 15 30) 31))
    (Leaf (pin_at 205509 63 300) (pin_at 205443 15 31) 32));
(Join (pin_at 205611 269 30) (Join (pin_at 205609 268 230) (Join (pin_at 205607 267 808) (Join (pin_at 205605 266 493) (Join (pin_at 205603 253 29) (Join (pin_at 205601 250 563) (Join (pin_at 205599 249 29) (Join (pin_at 205597 246 258) (Join (pin_at 205595 221 829) (Join (pin_at 205593 217 298) (Join (pin_at 205591 198 261) (Join (pin_at 205589 197 155) (Join (pin_at 205587 196 138) (Join (pin_at 205585 193 483) (Join (pin_at 205583 191 192) (Join (pin_at 205581 190 210) (Join (pin_at 205579 168 72) (Join (pin_at 205577 162 466) (Join (pin_at 205575 161 589) (Join (pin_at 205573 160 548) (Join (pin_at 205571 158 159) (Join (pin_at 205569 156 447) (Join (pin_at 205567 133 731) (Join (pin_at 205565 132 108) (Join (pin_at 205563 130 19) (Join (pin_at 205561 125 189) (Join (pin_at 205559 122 641) (Join (pin_at 205557 120 76) (Join (pin_at 205555 116 351) (Join (pin_at 205553 110 447) (Join (pin_at 205551 106 141) (Join (pin_at 205549 102 15) (Leaf (pin_at 205547 63 301) (pin_at 205512 15 39) 0)
    (Leaf (pin_at 205548 63 302) (pin_at 205513 15 40) 1))
    (Leaf (pin_at 205550 63 303) (pin_at 205514 15 41) 2))
    (Leaf (pin_at 205552 63 304) (pin_at 205515 15 42) 3))
    (Leaf (pin_at 205554 63 305) (pin_at 205517 15 43) 4))
    (Leaf (pin_at 205556 63 306) (pin_at 205518 15 44) 5))
    (Leaf (pin_at 205558 63 307) (pin_at 205519 15 45) 6))
    (Leaf (pin_at 205560 63 308) (pin_at 205520 15 46) 7))
    (Leaf (pin_at 205562 63 309) (pin_at 205521 15 47) 8))
    (Leaf (pin_at 205564 63 310) (pin_at 205522 15 48) 9))
    (Leaf (pin_at 205566 63 311) (pin_at 205523 15 49) 10))
    (Leaf (pin_at 205568 63 312) (pin_at 205524 15 50) 11))
    (Leaf (pin_at 205570 63 313) (pin_at 205525 15 51) 12))
    (Leaf (pin_at 205572 63 314) (pin_at 205526 15 52) 13))
    (Leaf (pin_at 205574 63 315) (pin_at 205527 15 53) 14))
    (Leaf (pin_at 205576 63 316) (pin_at 205528 15 54) 15))
    (Leaf (pin_at 205578 63 317) (pin_at 205529 15 55) 16))
    (Leaf (pin_at 205580 63 318) (pin_at 205530 15 56) 17))
    (Leaf (pin_at 205582 63 319) (pin_at 205531 15 57) 18))
    (Leaf (pin_at 205584 63 320) (pin_at 205532 15 58) 19))
    (Leaf (pin_at 205586 63 321) (pin_at 205533 15 59) 20))
    (Leaf (pin_at 205588 64 0) (pin_at 205534 15 60) 21))
    (Leaf (pin_at 205590 64 1) (pin_at 205535 15 61) 22))
    (Leaf (pin_at 205592 64 2) (pin_at 205536 15 62) 23))
    (Leaf (pin_at 205594 64 3) (pin_at 205537 15 63) 24))
    (Leaf (pin_at 205596 64 4) (pin_at 205538 15 64) 25))
    (Leaf (pin_at 205598 64 5) (pin_at 205539 15 65) 26))
    (Leaf (pin_at 205600 64 6) (pin_at 205540 15 66) 27))
    (Leaf (pin_at 205602 64 7) (pin_at 205541 15 67) 28))
    (Leaf (pin_at 205604 64 8) (pin_at 205543 15 68) 29))
    (Leaf (pin_at 205606 64 9) (pin_at 205544 15 69) 30))
    (Leaf (pin_at 205608 64 10) (pin_at 205545 15 70) 31))
    (Leaf (pin_at 205610 64 11) (pin_at 205546 15 71) 32))].
Definition path i:=nth i trees (Leaf (pin_at 0 0 0) (pin_at 0 0 0) 0).
Definition cvt l:=Result.P (id l) (ReadZero.page l) (idx l).
Definition check f l:=ResultCheck.drives_b f (cvt l).
Fixpoint test f i tr:=match tr with
| Leaf o s k => Nat.ltb k 33 && check f s 1 (sel i k) &&
 check f o 7 (land (op (slot k)) (spread (op s)))
| Join o x y=> check f o 7 (VExprBinOp VBinBOr (op (root x)) (op (root y))) &&
 test f i x && test f i y end.
Definition mask:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) [14;15;63;64;102;106;110;116;120;122;125;130;132;133;156;158;160;161;162;168;190;191;193;196;197;198;217;221;246;249;250;253;266;267;268;269]%nat) (seq 0 270).
Lemma verify:(let f:=ResultCheck.cache mask in forallb (fun i=>test f i (path i)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition m863:=Eval vm_compute in List.app (List.repeat false 863) [true].
Local Lemma slots : (let f:=ResultCheck.cache m863 in
 forallb (fun k=>ResultCheck.atw_b f (cvt (slot k)) 7) (seq 0 33) &&
 forallb (fun i=>ResultCheck.atw_b f (cvt (addr i)) 6) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma addr_ok i:(i<8)%nat -> atwidth (addr i) 6.
Proof.
 intro I. pose proof slots as H. cbv zeta in H. apply andb_prop in H as [_ B].
 exact (ResultCheck.atw_ok _ _ _ (proj1 (forallb_forall _ _) B i (proj2 (in_seq 8 0 i) ltac:(lia)))).
Qed.
Lemma shape k:(k<33)%nat -> WbRobMask.shape (row_at cells) (slot k) 7.
Proof.
 intro K. pose proof slots as H. cbv zeta in H. apply andb_prop in H as [A _].
 exact (ResultCheck.atw_ok _ _ _ (proj1 (forallb_forall _ _) A k (proj2 (in_seq 33 0 k) ltac:(lia)))).
Qed.
Lemma test_ok i tr:test (ResultCheck.cache mask) i tr=true -> wired (row_at cells) i tr.
Proof.
 induction tr as [o s k|o x X y Y];cbn [test];rewrite !andb_true_iff;intros [[A B] C].
 - apply Nat.ltb_lt in A. exact (conj A (conj (shape _ A) (conj (ResultCheck.drives_ok _ _ _ _ B)
      (ResultCheck.drives_ok _ _ _ _ C)))).
 - exact (conj (ResultCheck.drives_ok _ _ _ _ A) (conj (X B) (Y C))).
Qed.
Lemma cert i:(i<8)%nat ->
 id (root (path i))=id (StqFastTypeQBDMux.pin i 4) /\ atwidth (addr i) 6 /\
 indices (path i)=seq 0 33 /\ wired (row_at cells) i (path i).
Proof.
 intro I. assert (W:wired (row_at cells) i (path i)).
 { apply test_ok. pose proof verify as T. cbv zeta in T.
   apply forallb_forall with (x:=i) in T;[exact T|apply in_seq;lia]. }
 pose proof (addr_ok i I) as A.
 do 8 (destruct i;[exact (conj eq_refl (conj A (conj eq_refl W)))|]);lia.
Qed.
End StqFastTypeQBDRat.
