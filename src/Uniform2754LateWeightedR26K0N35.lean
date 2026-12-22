import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,35,26⟩
def factors := Factors.ofNum 5247 9686 5916

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53034380049d1d00d53034380049d1d0000000000000000000d73034380049d1d00d73034380049d1d0000000000000000000d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨497,65538,0xd5c281211c27cc1000000000000000000000000000000000000d724cb0d1d61bdb000000000000000000000000000000000000d751e708f0d311000d9061deb79ac51600d3fd8f83a8d0e8600d95ddb1e53eed5600d55431f9f0025b500d9d246d76ffff3000d5c302d6f95def400db35899a600059500d7266de4b2ff91d00db91b902ffbc90600d75e070a1ceca1200dba01a7da9c725500cff580b315db0e3000000000000000000000000000000000000d90811d52d6f668000000000000000000000000000000000000d9571470ad0a985000000000000000000000000000000000000d98b40d2c34f40000d7521f9c434730400d72adbf187e9bfd00d7c34416ed3aafe00d78ef332ed85cdd00d92c953ea61baae00d9085e84096e5fe00d98e877bf081b3200d95903aaf3c1a5100db00d2bd53eb83800d99996ea2623b9a00d9ef3bab7e34d0600d1f31cc553c96fb⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨747,65538,0xd96dadacff71f5e00d92e7432a20d42e00d98c5816c4d6cb200d944fb1d198138000d99b83b5d97ed5500d94720a04950d6700d9892f1052357a800d9211938d26479e00d924fa682647bd900d71b68e414dda9100d341e374c7616b600cf03526b6234046⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69693,0xd78bffc8c1002a900d791c97af43b4f300d795969dabdf84700d5bfbcd5200046700d5e89e3249635b100d5ffe937cfb721100cf4741c5d22125a00d1e6e9b1e5c74a000d34b301bcd8273a00dd4828c91befdaa00d91e5729cb04f3d00dd2b74ff2a313b000d900dc20fbe125500dbf82920a8302ef00d7982d9b4f6a96600db72841980d75be00d70758919fa20ba00d989fa58054592f00d380e15d044c3ea00d30b33a56440bf700c92f366e9b30e2200d78cd744ed01e6a00d792a0f7203d0b200d7966e19d7e140800d5c0f9e985fbb1e00d5e9db46af5ec6700d70093261ad946400cf4c8670376d0e000d1e98c07186d3e200d34c814666d56db00dbb0e4fff15000f00d91edfc9d2270d900db8c57b06f3407000d9015a8e1ea2ec900db4ebab3ee2b97f00d79905177b6c52700d9ee637872fbe7c00d707f71bd29fc1600d907e609d64687e00d38232879d9f38b00d14db77e778087b00c9369d11d1887c6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨574,77467,0xd564c3014efe01900d56a71c8bae2de50000000000000000000d35b8a01c9f25e800d37b1f33e0b940a0000000000000000000cbd14095cfb52f000cf256b5ba98c2d300db8eb0b4a28ab0f00d74ef7e2c2120a700db454d6b9b9647400d70b15f8aa502c700d9e1474dc62433b00d56e5d5291c512300d9325ee7014f67c00d38fe98c5a6553700d711fc24739fb1800cfb64c69294b27b00cda12c5c470c53500c5562ef5c1b7cf70000000000000000000d5665d1ecf72c0500d56c0e6410c4e0d0000000000000000000d35d6c4be6f7ba300d37d0e33ce658580000000000000000000cbda0395ab2606a00cf2803f5fd75b3000db08e0772e8118800d7504c1a5ee827100d9b214b2e180a6300d70c2f87c4a578b00d94230766087bba00d56ffba074eb9c300d79c522531708c800d391e09d092ed1400d5727c805c7a61000cfb92492909712100cd1b23ae310d2bb00c53dd06846b6f06⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨593,82919,0xd30fb1f49dcf6d9000000000000000000000000000000000000cfe41d536144d87000000000000000000000000000000000000c9766f7a260aace00d96f6e57fcfe36d00d52cdf02e8d9e8300d916fe460c0460a00d3bc8f655e0cd4900d77a8e9e897381300d313a25c207ac1e00d5b1bb436717d5100d1063c23a1ff04200d34bbfaf0f6534400cb98f7fbd15123f00c9d91afaa894b2c00c12e82010db9f10000000000000000000000000000000000000d3118aa69b1bf5f000000000000000000000000000000000000cfe7b170a177f1a000000000000000000000000000000000000c9794bbc3ee7cbf00d7ea88aa04feec000d52ebec9210385700d7764aa2f48f3bc00d3bf6a2eec3e66e00d5fdc10190b90af00d3157ec7d9f069c00d525d5378a6c09d00d1081706dbe515200d1c4b9d0b4e1e0100cb9b44fe78d04b500c944a98a80f45f100c1225c110849145⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨664,87161,0xd57c088d786d9c600d1cb64e46c92cec00d512ba2694adbff00d13fbb32f6081c400d35c72552bcca2200cf6b0994621cf6900d16c33643e49cc500cd2a97a9374f15f00cdd85d5b0df667b00c7239d07b74505200c534379313b921b00bbab0270bc96200⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨551,91084,0xcb86c9443bc6c7d00cb93a1f60b562fe00cb9c11e1b3465f400c7c95519d8344d100c90ee397f47fc0600c926f27059824fc44bf7adf9bb7cf37800c1fc822709787f200c35886734a4930200d381ea23c917cf700cf30730bf547f8b00d307dc325ffa83000cd909442d11761600d1369a1937158ff00cba1d16bc8de2f400cf22e93d939fa5b00c936369f09ac60a00cb33efcf2396fba00c38fc594630ef8700c17919ae4080c7a00b90e88cc343b90a00cb8a23a72a9bb8700cb96fc58fa2b20700cb9f6c44a21b4ff00c7cf476c241dfc700c911dcc11a7498200c929eb997f7727844bf987f4fa41ecad00c303299d3b80f3d00c35d6efd010de4800d370f86c89dc55900cf3290f6e4c12e900d1fbdc4c95298bd00cd9372fe05e9b1200d12c9fda4be32ad00cba52bceb7b31fd00cf1ce5ca64a3f8b00c9392fc82fa138700cb371bed885319100c394ae1e19d3acc00c177549464901b000b9160249b70a159⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨601,94210,0xc7b1238e19224a500c7bf139a23ee7eb0000000000000000000c50236b6990a53200c530b63893521d90000000000000000000bd1c9a5e0d9081100bf41672a7903e2600cfce8bfc6ee35b700cb67df4025a7b7100cf31920b09b365b00c9c89d27db1779f00cd5acb9293eab0700c7c8c990cd1d37f00cb3f068d4481d6b00c54fc3e56ff21c400c7713ff2b754dc400bfd72ececde065a00bdc7aa5d11e4fbd00b54119d9f3b64d80000000000000000000c7b8dcdb0fe190b00c7c6e0c0bc5ce670000000000000000000c508a0db2e50fed00c5375d62f31793a0000000000000000000bd374ae08214b1600bf4dc7906c91a4500cfbb4c00a3a145300cb6d2b7cddc1f0000cf26d68bb90d79f00c9cfa6e795f037d00cd50538a31590eb00c7d0a43d7a6cc4a00cb384ed32400eaf00c55691c8d6fc6ea00c76ffd0bfd1948500bfe47c13226fba300bdc54d4325a42d900b54eb5288d0eab1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨648,95756,0xc3e67c36cc28bc3000000000000000000000000000000000000c13c8f4c670e61e000000000000000000000000000000000000b9c6a24eed3cb1c00cd04b65f832c54200c792ec7a0ee883b00cb536a5621b6dd500c5f800d45e93aed00c97cc0c7150050000c3f2d88d7d23c6c00c75e36c2a6cd7a600c16b144477abc0200c3a01f53b2fd20a00bbc837d8c99326f00b9ff82d69a4105b00b1395d45a90d04a000000000000000000000000000000000000c3fe25b63656550000000000000000000000000000000000000c1511f2c4fc954d000000000000000000000000000000000000bb0d690dfcfa4f200cfb69d91cffea3c00c7a353364acc2ad00cf1d82fae3ec2ae00c706b6f67d47f7b00cd4048c977127b500c505548b3dffcaa00cb2698604cffe8800c180237e93a4f5800c75e095a10181d700bbf3bc17599ab1c00bdae46b73551a2400b1769fb5b8fc2fb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1515,96427,0xcbe27fc46c3a40200c3d948e0415a64a00cb37d3227a9f51200c3271491de4d43800c95a65e19c2c31500c1234b8fefc460900c738702fcc5629300bd9c941dc93bff200c35ec6b90622cc300b7bf604c56a6d7f00b9a04b946246dc300ad7300960299924⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨884,115803,0xbf10204fde960cd00bf1af5d0dd1725700bf22135fb79ba3500bb012ca93255d2700bb310aedcea5f6a00bb4c513e60cb21b44b1ae53176ad675100b3fb3c09ae691c800b55651cc6d65ae300c928d5331a6919700c367116e3ec825600c73f4b39181fe9c00c1716c8c920349200c523a8e13b7f9cf00bf26ec63a1070cb00c1ad4e329aaee9400bb5d9ff8602ce0300bd7d4db3ca7df3400b58c9b260f2b2c600b3bfa15b9dba0f500a9c922e86c10671⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,113275,0xbb1a51a97335f8e00bb24beb463c9add0000000000000000000b71ee793c67706d00b753744069d14080000000000000000000af1f6307f2ebe6200b137aa4d2a16a5200c52080a144004cf00bf590dd1e89530f00c33d2da74e8820b00bd6b711157f60e400c12a54a71f444df00bb2c078df192eb200bdcd24ab62d0e5600b7768df01a0be7100b9ccf053b82902b00b1cb8e188d0ac6f00afdcd9eed81b79800a5f23f25c9b1323⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨321,111681,0xb73474a5b670409000000000000000000000000000000000000b35bab355cbd2b5000000000000000000000000000000000000abb122376b83cee00c12409e50aa448b00bb5cf3eab76083900bf463489596670b00b9764582b462dbd00bd39bcad61add6700b73d0b919f6fa0800b9f27a26ff2686d00b38ffe0e8b4f10e00b701a8d3333b1c000adb12c4a7b916ea00ad0450c467e3e1400a1d650df0ecdfdb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨343,110922,0xbd33da748383e8d00b76e1e18b1fa5fc00bb59fa8c61a8c7900b58b0bde4f47b4500b94df5687b76e2800b34ea4e8fb14e8e00b7062339a9ff3ab00af90a36e7fd8bf200b1fe8b5b22c950e00a945f6610e5389500a7f67cb0bfd92d0009d768d1ee45e960⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,111597,0xaf3daa8d0d772ec00af4982093738de700af514907556b94e00ab2db2433e4ebf700ab66595e891eee400ab86a10aa3ec72944a1a6ec67ea1a78500a51a3fae4b168fa00a57f27192fdb21e00b949bcd8e00474200b383fa1cc7377d100b76f04d0f0eff2f00b19d5a06610bee400b55b41eeb676f1a00af56957a85c812500b30593f9cc02b4a00ab9b1cdf25f924500adca2bb14051dee00a5bce82412e9d8600a3d3e4a360a9a810099f45ab2d898766⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,112434,0xab4f68493ae52ea00ab5b4557740ca0d0000000000000000000a74f34ccf335d2f00a78d2f5ed92b7ec00000000000000000009f3f9f33453b5f500a161d27e2238b0e00b55b0adcc5d553d00af942659338c42500b37ff5917ec7f4e00adac71223c1b9d300b16b276afd840f800ab638d3c929b9a300af17959f079b25d00a7b6973ebda584300ab1133ce6a9a0ae00a304702935583a200a11c376f5fa5041009726d3c0180efbe⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨273,112495,0xa7700bba49be872000000000000000000000000000000000000a396938ed8396310000000000000000000000000000000000009bf3b61884c00ed00b16e4a950842a4900aba7e8b6f33ef9e00af95d99afbbc9eb00a9c2dc61b4ffafa00ad82a97fa9b71e500a77a0af554351cb00ab2eaf2c174ce4400a3d42084d0d5b4700a732798e4a21865009df2e13f43f43e5009d410894080015700931ba514b0521a4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112484,0xad881c656da4f9100a7c2d9e22d96a4200abb261614cde7b500a5df690911d5b6000a99d025b72c97a400a38fecbd7f644cc00a73ed77c0a88a42009fd6b96353ed2f800a331d9cb09bcf3d00997d69e002b540d00992c42bc02dd3da008daef19d0a5c789⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113147,0x9f75e70b4e02649009f83736b8db7785009f8c7e0a362225c009b5e7489481f1cd009b9ea80e27fc7ec009bc2f364d38a10c00915f31d6e43802b0095338dc74ac3dcb0095a1a7ad5eb00b700a99aba5539ce55f00a3d65986c47718300a7c215f4c218d5f00a1ed19c022c303b00a5a3353b4bf9830009f927ada84a61b700a3363ca48291c42009bd9c28c639dbc0009f09b850f2f361c0095e77c7436c9c850093311b56de52239008505ffb2323b6b7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113821,0x9b74a73b63d2dcb009b8242d315a18cd00000000000000000009762828e642afd80097a8fc6f0583b1d00000000000000000008d131172a5c653d0091356f644ddc31000a5988947c5e9431009fd20e3f445d77d00a3bd41f102e9efe009de647ff329d93200a19de7170781f6f009b8ba2485558f2b009f370fb7cf957c40097d754e02e34f65009b209f07ced31820091ed16aeb44b84e00899ff3055dad311007b9f49d49eeea05⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113933,0x977b57f485161ae000000000000000000000000000000000000938003d513853f2000000000000000000000000000000000000890fbd86823ef0b00a19349defcc49de009bcbdb3b0384382009fb75ffdff16a1a0099dfe8b5e39cc68009d98e07cec9e0a1009786554f2fc1c95009b33cdb421c9fcf0093c4689c17d613d00971c32227255894008d6816a45cb5602007f9fa7d7481774d00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114301,0x9d8c3065d717f830097c3226b0b17393009bad4b2fd6cc7730095d3506fa41bc04009989f1e697738dc009373079dc3348aa00971cc4bf801324f008f8014beaf97b7f0091c9f66c68e789900853bcfcdbe593200000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116131,0x8f1e38aacf6ecff008f2f604992bb3ef008f3916d64456ee400896fdb6de3e32a20089f2b802e13ecbf008b19927ce9a8baf007b863aebf44f323007fdd315fe70cd49008146a1d5235785500997a821a9b710f50093ac0daa8e26860009790d6b738178750091ae6f1d14124f800955e600380ab8df008f3fb51f15a8ea50091c89b9cad13090008b2dec37db6726b008bfdee2a19a3acb00817aada5f8b05060000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118875,0x89dbc4b1444ff980089f7bb57520ea970000000000000000000850ef48138833e20085859835467890f00000000000000000007725f01a64bc43c007bec10fe383c889009552efe400cb21d008f7b698bea7637700935d935405c00dd008d721a6801a1ee4009126bd081972b07008b051ee34fdbaec008d734c2209af0d60085ce9bb7b7ef9f50087bb6048701a48a007d867b32fdcc2260000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121230,0x85893337d7820190000000000000000000000000000000000007fdcb0b465e7301000000000000000000000000000000000000732f197e3a6d8b300911f20c4c68513a008b3ea3cfdaadab4008f21f56333e438800892f94b1f1bc364008bdc038be84b45700859cc5b972fbae20089249fdb0888597008152990f2ec67f2008372e8e54d009b500792620850668b0a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123223,0x8bd1b0f55a45c81008700865771f63e40089cdb3f5f9f18b10083de7ac0fda4e25008770cbc6fd833de0081381e1874982be0083b286c07ac641c007bae3f1525e2b9c007f0cc447b2228b6006f6a593d582b21c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 9790943127408563659398122607697313709634351983394445072250887907

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
