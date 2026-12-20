import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N52

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,52,32⟩
def factors := Factors.ofNum 4741 7589 5223

private def p32 : Recipe := ⟨0,65537,0xd129ee36732591900cfdcb0571ea282700d329ee36732591900d1dcb0571ea282700d529ee36732591900d3dcb0571ea282700d729ee36732591900d5dcb0571ea282700d929ee36732591900d7dcb0571ea282700db29ee36732591900d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨176,65538,0xd77012214963ac500d77120052e9998900d771d146c340c1500d7aa60e555b2b3700d7b2cde989304ad00d7b79af365d714300d7303ec42fbde9900d77436febac19c100d7991afd225149400d9d75d7890ed76900d5c770dff41f08c00db3166ea11ec8ba00d726443cc73ea2c00db84a1e9143e37400d7724a0a345a8c100dbdedbd7c38a93c00d7baa6dac3aaa5f00dd0ff2a34e03dd500d7afaecaa598fc100dbb3a825f3af66700d16d7f94d6f6efb00d76f608d6a90c3400d7706e714fc6af800d7711fb2e46dd8300d7a9825e9f0c4d900d7b1ef62d289e4f00d7b6bc6caf30ae400d72f370bb1e242800d7732f463ce5f5000d7981344a475a2400d7dd0639622fc5900d5c6a07180767f200d93542070dc4dfe00d725bae7a5d0ae000d989cb3b4964ed200d77198765587a3000d9e55735574785700d7b9c8540d0440000db1201d7cdbb7a500d7aea71227bd55000d9983a5b9c79b7a00d164c6409032c96⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨262,65538,0xd78b1f7b9f2408300d78d59f74b58aed0000000000000000000d73dc1a89e18e9300d747b51777db6fb0000000000000000000d37f5dac6affeff00d50e7a25a7ba9be00dbba61d90531fdd00d791ff341b890ea00dbcd4e489a1e12f00d79f7271d67a30300dbc9f133fedb0d200d78edfc325ae3ce00db9ff8deaca77bb00d74e195d3cf122a00db29d269cb091cf00d5465f17a71397700d5bf2d9361ce64c00cdf08d4fe662ed60000000000000000000d788fa19608dba400d78b338e3c5dbe10000000000000000000d73afbf2f7e5e2000d744eaec0e89ffb0000000000000000000d36fa686edb740d00d50675f569be2e200d9c594c26f5827c00d79067eb8f385a300d9d9da8408ee25e00d79da184fdbcc3800d9d754a85f4385600d78cb8a70904e7d00d9ad59d21b7f61100d74b4c5d4e2932a00d933154348be4bb00d53e420c0e3819c00d3b8abda6d90a5e00cd52f0ff4c7dff4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨188,71022,0xd5ea8a7b4ea110c000000000000000000000000000000000000d5340592d0d4174000000000000000000000000000000000000d14948ddcdd50d300db9a9182fc7796e00d7644dac61af61200db70cbd7a0bd99500d73aa6f5fb3702600db328456a8f724700d5ee189b0bf903e00d9c16b396636e3800d53fad32a46e08a00d7ea3d87e782b5e00d1c651fa514a5a000d3231f5ca57a15800c9ab89d46801057000000000000000000000000000000000000d5e17da165f3fc1000000000000000000000000000000000000d5299edb41f25c3000000000000000000000000000000000000d11fa25c756b3e200d9a8d8d51df3afc00d760c63eb6273bf00d97ee058f3ac72d00d736aea97aadd3c00d93f2c42da6692f00d5e5073909bc59100d7d5f5cbd7afbf600d53532d3bee386300d70096ef83f6f4800d19b02729fd66a200d12258f17a7008a00c93ef4a2f7feb17⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨305,78170,0xd900ccb4ba5050d00d5936283d67407600d7a3beb6d99772500d53e9ca1e15725f00d737a6fb8e1019900d3afc462954e43800d5912cc2fa9f88600d1ccdc968a2084a00d36f16f4dd2e4ad00cdc0dc4ba83de2f00cd2001d72296b7200c53818a1263f72e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,83568,0xd13246dbef10cfe00d139ea8305b44e200d13eeeedb5d3e8b00cde43e7248a161600cf12b4d13fb21d900cf2545be725c74100c739474eaa71cd000c998f52b1d733f800cb11f3ec2862d3e00d7b9a644fd5e60100d3687f111faeb6500d74c4f26d2fb5e300d30797e7f6f238b00d5bd0bb18c93c9c00d14259fe3ad390b00d3f426f9433d21400cf310dc7db6763000d1773e7750aa77100cb3c78b291fe6de00c9a0bdb1cc91d1100c14e4864040f35f00d131e734d34e93200d1398adbe9f211700d13e8f469a11ac000cde36e2ee8eed0f00cf124caf8fd8d5500cf24dd9cc2832bd00c7360355fec8f3000c997d4d96c42e9100cb1163c34fcaa8b00d5ce35de216aed400d3681e7798a628200d55d8d793363eb800d3074ff5b36bc7500d3d61546d59411a00d141fa571f1154000d30a1d3f0734a3400cf30a5a62b8e1ac00cf9448d1dd8453500cb3be889b96642a00c7a8ba73016272700c14c13e8042a555⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨456,87310,0xcdaa759f83c1f8a00cdb474d5e4d1eab0000000000000000000cb4fac5c5b44ce100cb78d20e418af610000000000000000000c503ed96bea9f5400c70fc95cba5677000d55504c86174a3700d1119e41e47f9bf00d3eafdfc40b7c8000cf7e2897647e2e900d339a8e6ef9b8d500cdbb65296dd721700d153aff9f9579ad00cb9420117eeb3c100cdfe157dd2733e800c784b7f1dca639400c5ed18786bff7eb00bd9582807ae1aef0000000000000000000cda90bb42f60f0700cdb308b44d38f3f0000000000000000000cb4dcf1a20ed89b00cb76ec72de5c1400000000000000000000c3f52ef3e550e1d00c70bf76e0a6c5f200d365fe1eb34e57f00d110faf92206add00d30314e6a1b86b000cf7d2c055f8e76700d14c39ecf99dcec00cdb9f7860bc5e1800cf69ff061fa508300cb923529f18b6dd00cd11e95e9ce5a0c00c780cad647c888700c509b9e6edc056e00bd6938b4eb5bdda⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨522,89413,0xcb20818822e2b67000000000000000000000000000000000000c7d03e28e3b5c30000000000000000000000000000000000000c1ba3d66b27951e00d1e1b119d732fd600cd7ede279c579b300d152b2f199284a200cd04f0ddd10f41b00cfa596aa6d3ec5900cb25d9dacacc26400cdbb6c8609e450d00c7fedc793b61bbe00cb3d3e5b3575a2500c395a265938273900c327d1606e167ce00b9a5a2024342983000000000000000000000000000000000000cb1e79d4906ca2c000000000000000000000000000000000000c7caca92bb9e044000000000000000000000000000000000000c1a2c02d6cec40900cffa818f958fe2500cd7d262db46875300cf661042499bedc00cd039121a5326cf00cdbf45c67cb53df00cb23cedce4cace200cbd94b0cbaeaf1900c7f94a9d1809b1e00c9554afd990760c00c389f77b5e29c3500c138c0142f9f7df00b96e37346cfe3fe⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨508,90998,0xcd536c7b43acf0100c9f8d25b02d5ca900cbd6e41671d0df900c9501f84294d45200cb1e1ef18c91d0b00c76baa56ec2337f00c9216b50803c80000c52181af94f975c00c57bf4ad64ab14800bf4fe0e04111a9400bd5b2a8e494148900b54199d18cfd3fe⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨398,92934,0xc38c2cf79446c7300c3990b59afd82d100c3a17f01cc0bca800bfe7adeb6e3567a00c11cc7187829c4900c1341a88b1a36e066b9072394072760a00bb392cb3de0c72d00bba125ee0a10fc000cb951e17234a48600c73cecfe1562fe200cb1006044a6044400c599be50d75f3cd00c93bda86ace895300c3a7411781d8a3500c7291220dc7fc6500c142e7cb6cc463d00c3534d080d504d000bbe0c7e4f98e8c500bb18f32225d922700b1c0b14c0a52ded00c394cbc5176f27100c3a1aa2733008ce00c3aa1dcf4f342a600bff6fbc58c0366c00c1246e058710c4300c13bc175c08a6d966b931a4d8791a97100bb4795bdb6a10ad00bbaf8ef7e2a593f00cdccd9d2e22d28700c742a91d45ea54600cd357258317bb2700c5a14a6d78d1e5400cb674e7ee40234900c3afdfe5050103300c951f09751d57a800c14a8eb87bab63600c581fac900e531000bbef30eed22324400bd3f99d5007e19c00b1e8bf9251532ab⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨740,94483,0xbfce678034ec86f00bfdc799f9c72f630000000000000000000bd2aea2bc8d9e0b00bd59c5b0140602d0000000000000000000b5ab129883c2e4800b7a8ba8528d76c900c7e2a50303ceb4b00c377019b443692600c73f06ed40d415f00c1dd349319ca0c200c56da459abef78500bfe646e5d452c0f00c35a7da0062a7fd00bd7901b1d7fc6d700bfb23fedea9d86700b92c89b1e16bb8400b7713aa81d959f700af15f634f8ee57f0000000000000000000bfe45317c3e03d600bff2983f66764e80000000000000000000bd3f37a6ffd061200bd6eb03797286280000000000000000000b707d6054f0d40f00b7dae85ca8fec6d00cb12859342fe66400c3855cb9e29f3ca00c96aeaa9349743400c1f06daa48d35fb00c79ff1cde20ed2200bffc884a30fe9af00c58a28986203a8900bd8e4fe18fbe64600c1edfda96dbc62600b946fc52fbf173e00b9a40671ee678cd00af6268bc7d2aba2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨830,94912,0xbd151240a44639a000000000000000000000000000000000000b9879fefd11a16b000000000000000000000000000000000000b366a00135d719100c51914717340a0900bfb3f4afa42c8f200c37297b120130aa00bf15007b75ad76e00c1a9963fb0a95f800bd1b82350ede46400bf97c488e3dae3300b9b879092e3a85700bd05d9569fc47d500b53e94b74dc10a800b3bb9053060285200ab28bac7e982f99000000000000000000000000000000000000bd2b08845ab4f8c000000000000000000000000000000000000b9b24de2e2cbb4e000000000000000000000000000000000000b3ceb48e826897a00c73fbfb96ed3acd00bfcf679d6ae462e00c5a5937f8634a9300bf27bd873f3ff2300c3e422e343bf2cb00bd31aed0120cecf00c1cfdd9a98f3a8300b9e4a0269cfaf1800bf29df55028f4d500b5774b4279828c700b5f89615f1fe2dd00ab9b6490edb7295⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨945,94939,0xc373cb379ac16c500bd15602d4a1b56700c1e9e986cd1a87400bb62fae98ad240f00c1188a1f8f675de00b96f303e46434b800bf0955d6d7b609800b71bb7e377af0d400bb44e720673b83100b18076d129c57ba00b30c582832e6dbd00a7a58b72fbe06d5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨518,106540,0xb72729690088b4300b7313c77f837d1f00b737da5209ffb3e00b34e2b6f14cbdf600b383eb5a1a3f2cb00b3a28b90c797e3466ab92df9835db44600ada48ed3d24943c00af1728057d1c35100bfe144d316ef90900bb35a964e39e31c00bf1a8898f9cd69100b95de2190810d3c00bd1f2467794af3100b73c5c549373c7900b9e0f613577099800b3b5faaf173044600b7032d1e751fc7800af414f52f966cbd00adcb4ca59a1a2f600a529abefc5c34bb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨278,105617,0xb35ab1cc7d23cab00b3655d0860e5c070000000000000000000afa3d46900d876100afe279b03a2cf020000000000000000000a92f1b394b9ff0800ab189549db7072200bd0f879bc4882bf00b75a5d70248941200bb41d4d485fba9c00b58ba87f3a7bdb600b94c63dcda8e46700b36cccff1e3e7bc00b7200231eea90f100b106195365597c900b3537b1ab50ad5e00ab8def73d135f6600ab1d66b812620bd00a15f9df1cd40302⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,104842,0xafa7071b22cd33e000000000000000000000000000000000000ad160fe8530c333000000000000000000000000000000000000a5e5392a484ccd400b93afd1efdc8e7e00b3905bab496c78300b778a60731b85db00b1ce21370c5b3fa00b58a32cd25113cf00afb0ba5ff2590fa00b35afc7bfc851cc00ad373ab7b402ee700af9d93cc8a07d8500a7a0c3266e165d900a74af9d0c86ad70009d739cbe71fca1d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨422,104651,0xb577997131c2f3500afd9fbe77be0e9600b3c16edb68f7dc400af119246573b66c00b1d4e0e1195e51b00abfc91340c3e5d900af9535d4d60655200a95bf55c57ffe1700abc673b8a10c85800a37fd1964a2d42100a358d14d37b16b70099576b11cb3ba2e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨303,105673,0xa90edb952287a8000a917db183c81d3600a91dc3f9bd4993700a52bf97c8109c1400a55d2d9426d337d00a57936a909d3d22669d3c70f0d49e75d009f6534700cb08ab009fdc04c500fb77700b1c3b5543f053cd00ad19018e3f0a26e00b10ac5a874a84bc00ab3f53a9d0941eb00af1048a6d3a71a400a921cab0ef2fab400abc560b07e8737a00a58b00fa9ac084c00a7d8603de33bbfd00a1125de8ad1cf7a009f7cafd23e21ccd0095d39ace6c12a86⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨268,106604,0xa53e17882550a7500a547c9c4c3d09250000000000000000000a1751343795db0300a1adf25fda4567c000000000000000000099fcfdef25c64e9009be01b25fd2794300af090274b9d6ca300a9462247620c1da00ad36ca7a50b6e2400a7705f86d732d2400ab3cc7795ebd3cc00a54e8b7a48cc54d00a90cdcb9e6c9e6f00a1d3d6b168af9ac00a53233e18913cdb009d54bfa41ce0f07009bebd3cd73fc60a0093221fb6325618d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨289,106716,0xa1823816d5bbc1a0000000000000000000000000000000000009deca931cc0b21000000000000000000000000000000000000097a03c6bb489a7300ab37cc8604c07c600a57d15d3a0290ec00a96df5c491d52eb00a3af79966b89d9300a77722a496e1c0a00a18b15158ce500c00a542226e1ebac56009f143c5409fdcae00a174be0a15f0d8c0099676174f28ab2b00992a226606bf3a4008f41e4ce835053f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨386,106839,0xa773cc95db4ff5700a1c31276587430500a5b39d3360069e1009ffd9e7d6dcaf7600a3bc7a596d610cf009dcee6639b3eac500a1773643529b826009b3505fa8340b97009d9b38671ea437500954e8568eef0d5200953bb88cff77ed7008b324f3a266aff6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨265,107883,0x99ee2b4a069d06b0099fe8c9f1edca92009b04a757572160200970d1b5a11d40a8009738cdfe92f1f03009751b3fda2af2f7668f21e4aaf4c85df00913edec78fa0dd40091a66c7238c528900a3be4aa694bfc4d009f0b2a8058c77f100a3023279c0615fd009d295cc6366fee200a1021cf41e39d69009b085180b49db90009da526f205d3d2500976180b345472410099afa532b89996f0091e5cc9531fa5090091675217e2c465b0087b108c5aec00e9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,108689,0x9723e70dd7eb56d00972cbda504c2e0e00000000000000000009352881094d601b0093854172e3b941a00000000000000000008bdc0555d74ed51008db596c35a3e37b00a105a6b9d82e5bd009b364f2f86c5ee4009f2d152bca130e3009957f2a63ec712c009d2d4e1d901d7d9009732e63efa8ea530099f6f6f9b2eb19f0093a70b7b7f7d10000971b14f9b8e45c4008f3344914b01acd008dda34eb6c040da008512c4fadb8caa7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨256,108617,0x936575be8527ab40000000000000000000000000000000000008fc47811f0c5313000000000000000000000000000000000000898a91b792b9aa0009d3479594e527ca00976be59a0dbb778009b63eae2161dc98009595276642f0397009967175515e408200936d91dba79642400973035a6d36505b008ffa1bcb673296600935d83a0f3ef9ef008b4c4edb48da1d8008b236693334d28f00813656e722a3977⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108557,0x99718fec2e6c69e0093b161bfd5734990097aa6db2b4bf37a0091e271dc2fd17cc0095ad42b14755c1e008fb10e1f870059e009366ac0953bfa55008d1fb4402720f6c008f889d9b2bf318900873f708ffe1975000873a95bfdc3fbc4007d18d7b1b3bc4bc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109146,0x8bc64f81671fccb008bd4fb350c54283008bdec592e1390570087eb6ecbf1f350200891cf4b32ebfe8d00893323843a4c90d007f701d75b47a0ac00831413ba9fc3b5500837049d9947b2730095adb058bdc0d10008ff5f2fed5568990093eabd811498b3d008f13c1727eeb7a90091e4e8d731bb417008be5415e4017546008f8760a42c1e32100894114606b33192008b8c99280e15f870083aac5ec7290805008194b19905cec06007510a74573f600b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109746,0x87f196b49b54341008900b6efde6351000000000000000000008512119c7f0394600853f8c18a4be71900000000000000000007b377e608862fbb007f1cb7bb548e34b0091d5ab62e4f6204008d115a324b7b94900910ade8e2a3fb86008b2b0d999a7c8bc008f0727cafc83d0700890627c1775372b008badef33122f13900855d6251e6caf5a0087cb0e2aea5ae0e007fb9e13ac55d20800799c1a530b9a08e006d2ff916e03c58a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109926,0x8512c0200e178ca000000000000000000000000000000000000813a19aef16b555000000000000000000000000000000000000773712db8e3c305008dfcfc074c3cd97008928022b0921ca9008d20a6f25ee3c390087433541898a34d008b1bc7f625c9bd10085199e86296f2de0087cb69403670e8c0081686800217afa80083d72f97095d009007b4c42efa47826f00712e75503a97e9400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110656,0x8b106b5fb59532900853bfa254af9be3008931eb1042f8d7700835493a7a57168f00872646844702faf00811ecce66d1114e0083c39ec851c11ad007d44c50bd2c028a007f892aa1974a80e00736986335e50f820000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112986,0x7bd581b31a7a30c007bf00702fd86b77007bff0b2466bc75500774494eb693ed580077b33c3551b3e070077e9b6437d144c50069beb6e458cfb43006f1121df81220d4006f75e92e1fa52d9008717a6bca502f400081418066caf6da100853129c12d795c1007f4e433f04acf7c0083157de0d5a8334007d04a33a34e6cf6007f7c4c488151eea007906105ad2507450079cea23913d2b99006fb17d90a9b6efa0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116248,0x7795d1a62aa677a0077ac23b24d5e4ec000000000000000000071fa7cb2178bf80007362b1929f347bf000000000000000000065507bf73bd4ecc006b19a54045bbc13008308dc1d04b2e45007d2cc791e67cd48008117e324e5fdeee007b2d72b727317ac007de76e0c8004e960077baed701101018007b408620d5fe8530073a125a569a5d3c0075a354714af1b43006bbf00792f57ecb0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118924,0x735c1c8b70292940000000000000000000000000000000000006dd4d8b07e54c42000000000000000000000000000000000000615af8d77192b01007dd535c3d8e2271007907c7a9c6c6d94007be40abbb31f83000770175568d5bf8000799963cfebef66000736c3295b75d671007706eebece0bad7006f4149f1599781700716cdc4d68a69fc006750b363f04f5dc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120964,0x798c28feb75729f0073ba156638dde640077911a903bf70f20071a66b0944a949d00754a706b63fc33c006f1f909a3d215e4007197ff60bfdeae80069b49318f53c637006d10355dc7fc7ef005d9ecc0f14e1a1d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 53249890859098771347318028429973260792807564638816786047982997

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N52
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
